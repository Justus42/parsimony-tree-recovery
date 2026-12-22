#!/bin/sh
# run_gapsearch.sh EXE n k [D] [jobs]: every shape with n leaves, one output line each
exe=$1; n=$2; k=$3; D=${4:-8}; jobs=${5:-4}
python3 ../nachrechnung/shapes.py "$n" "$k" | xargs -P "$jobs" -d '\n' -I{} sh -c "echo '{}' | $exe $D"
