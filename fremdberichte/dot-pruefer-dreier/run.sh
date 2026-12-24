#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONSAFEPATH
{
 python3 verify.py
 python3 check.py
 python3 pilot.py
} > actual.txt
diff -u reference.txt actual.txt
cat actual.txt
