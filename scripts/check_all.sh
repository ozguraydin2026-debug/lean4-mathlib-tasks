#!/usr/bin/env bash
# Checks the tasks outside Docker. Every reference solution must get the full score,
# every statement file with its `sorry`s must get 0, and every file in checker/attacks
# must get the score written in its first line.
#
#   bash scripts/check_all.sh                 all tasks and the attack files
#   bash scripts/check_all.sh TASK...         only these task folders
#   bash scripts/check_all.sh attacks         only the attack files
#
# Run `lake exe cache get` once first. LEAN and LEAN_PATH may be set to use a Lean
# installation without Lake.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"
LEAN=${LEAN:-lean}
if [ -z "${LEAN_PATH:-}" ]; then
  lake build || exit 1
  LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH

TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
fails=0

# score STUB SUBMISSION DEFS THEOREM... prints the score p/q
score() {
  local stub=$1 sub=$2
  shift 2
  local d
  d=$(mktemp -d "$TMP/g.XXXX")
  mkdir -p "$d/stmt" "$d/sub"
  cp "$stub" "$d/stmt/Task.lean"
  cp "$sub" "$d/sub/Task.lean"
  if ! "$LEAN" -R "$d/stmt" -o "$d/stmt.olean" "$d/stmt/Task.lean" > "$d/stmt.log" 2>&1; then
    echo "statement-error"
    return
  fi
  if ! "$LEAN" -R "$d/sub" -o "$d/sub.olean" "$d/sub/Task.lean" > "$d/sub.log" 2>&1; then
    echo "0/$(($# - 1))"
    return
  fi
  "$LEAN" --run "$ROOT/checker/Checker.lean" "$d/sub.olean" "$d/stmt.olean" "$@" \
    | grep '^SCORE ' | tail -n 1 | cut -d' ' -f2
  rm -rf "$d"
}

expect() { # NAME EXPECTED GOT
  if [ "$2" = "$3" ]; then
    printf '%-70s %-5s ok\n' "$1" "$3"
  else
    printf '%-70s %-5s expected %s\n' "$1" "$3" "$2"
    fails=$((fails + 1))
  fi
}

check_task() {
  local t=${1%/}
  local spec n stub
  mapfile -t spec < "$t/tests/grading.txt"
  n=$((${#spec[@]} - 1))
  stub="$t/environment/project/Task.lean"
  expect "$t reference solution" "$n/$n" "$(score "$stub" "$t/solution/Task.lean" "${spec[@]}")"
  expect "$t statement with sorry" "0/$n" "$(score "$stub" "$stub" "${spec[@]}")"
}

check_attacks() {
  local t=tasks/ultrafilters-as-natural-families
  local spec a want
  mapfile -t spec < "$t/tests/grading.txt"
  for a in checker/attacks/*.lean; do
    want=$(head -n 1 "$a" | sed -n 's/^-- expected score: //p')
    expect "$a" "$want" "$(score "$t/environment/project/Task.lean" "$a" "${spec[@]}")"
  done
}

if [ $# -eq 0 ]; then
  for t in tasks/*/; do check_task "$t"; done
  check_attacks
else
  for arg in "$@"; do
    if [ "$arg" = attacks ]; then check_attacks; else check_task "$arg"; fi
  done
fi

if [ "$fails" -eq 0 ]; then
  echo "all checks passed"
else
  echo "$fails checks failed"
  exit 1
fi
