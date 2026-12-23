#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT HUP INT TERM
python3 replay.py > "$tmp"
diff -u replay.out "$tmp"
cat "$tmp"
printf '%s\n' 'Referenzvergleich identisch.'
