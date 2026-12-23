#!/bin/sh
# usage: ./run.sh [folder with verzweigt/ and dicht-am-weg/]     about 5 minutes on 4 cores, needs g++, numpy
cd "$(dirname "$0")" || exit 1
export OPENBLAS_NUM_THREADS=1
g++ -O3 -march=native -fopenmp lines.cpp -o /tmp/pr102_lines && g++ -O3 -march=native -fopenmp branching.cpp -o /tmp/pr102_branching || exit 1
R=${1:-../..}
echo "== region.py";              python3 region.py "$R"
echo "== arms.py";                python3 arms.py
echo "== branching.py";           python3 branching.py
echo "== branching.py control (accounts set to 0)"; python3 branching.py control
echo "== contraction.py";         python3 contraction.py
echo "== misc.py";                python3 misc.py
echo "== hunt.py";                python3 hunt.py 8 40000
echo "== literal.py";             python3 literal.py 2 45000
echo "== control: B shrunk by 3 percent must be rejected"
python3 region.py "$R" 97/100 > /dev/null; python3 arms.py 2>&1 | tail -1 | cut -c1-60
