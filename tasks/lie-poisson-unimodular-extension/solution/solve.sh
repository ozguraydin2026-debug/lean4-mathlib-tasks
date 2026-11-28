#!/bin/bash
# Reference solution: puts the proof in place and checks that it compiles.
set -euo pipefail
cp "$(dirname "$0")/Task.lean" /app/Task.lean
cd /app
lake env lean Task.lean
