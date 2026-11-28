#!/bin/bash
# Grades /app/Task.lean and writes the fraction of graded theorems that pass to
# /logs/verifier/reward.txt. Runs as root in the verifier image built from tests/Dockerfile.
set -u
LOG=/logs/verifier
mkdir -p "$LOG"
chown root:root "$LOG" 2>/dev/null; chmod 755 "$LOG" 2>/dev/null
echo 0 > "$LOG/reward.txt"

mapfile -t SPEC < /tests/grading.txt
DEFS=${SPEC[0]}
THEOREMS=("${SPEC[@]:1}")
SUB=/app/Task.lean

if [ ! -f "$SUB" ] || [ -L "$SUB" ]; then
  echo "no regular file /app/Task.lean" | tee "$LOG/grade.log"
  exit 0
fi
if [ "$(stat -c %s "$SUB")" -gt 2000000 ]; then
  echo "/app/Task.lean is larger than 2 MB" | tee "$LOG/grade.log"
  exit 0
fi

WORK=$(mktemp -d /tmp/grade.XXXXXX)
cp "$SUB" "$WORK/Task.lean"
chown -R builder:builder "$WORK"
chmod 755 "$WORK"
LEAN_PATH=$(cat /grader/lean_path)

# Compile as the unprivileged user in an empty directory, then stop every process it left.
cd "$WORK"
timeout -k 10 1500 runuser -u builder -- env -i PATH=/usr/local/bin:/usr/bin:/bin \
  HOME="$WORK" LEAN_PATH="$LEAN_PATH" \
  lean -R "$WORK" -o "$WORK/Task.olean" "$WORK/Task.lean" > "$LOG/compile.log" 2>&1
status=$?
pkill -KILL -u builder 2>/dev/null; sleep 1; pkill -KILL -u builder 2>/dev/null
echo 0 > "$LOG/reward.txt"
if [ "$status" -ne 0 ] || [ ! -f "$WORK/Task.olean" ]; then
  echo "the solution does not compile (exit status $status), see compile.log" | tee "$LOG/grade.log"
  exit 0
fi

# Grade a root-owned copy of the compiled module.
install -m 600 -o root -g root "$WORK/Task.olean" /root/submission.olean
LEAN_PATH="$LEAN_PATH" /grader/.lake/build/bin/checker /root/submission.olean \
  /grader/Statement.olean "$DEFS" "${THEOREMS[@]}" > "$LOG/grade.log" 2>&1
cat "$LOG/grade.log"
score=$(grep '^SCORE ' "$LOG/grade.log" | tail -n 1 | cut -d' ' -f2)
if [ -n "$score" ]; then
  awk -v s="$score" 'BEGIN { split(s, a, "/"); if (a[2] > 0) printf "%.4f\n", a[1] / a[2]; else print 0 }' \
    > "$LOG/reward.txt"
fi
exit 0
