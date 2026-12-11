#!/bin/bash
# Full n = 8 run in resumable pieces: about 50 minutes on 2 cores. Finished pieces are kept in res8/.
# Build first:  gcc -O3 -march=native -fopenmp -o commute8 commute8.c
cd "$(dirname "$0")"; mkdir -p res8
piece() { local f=res8/$1.txt; shift; [ -s "$f" ] || { ./commute8 "$@" > "$f.tmp" 2>> res8/log.txt && mv "$f.tmp" "$f"; }; }
piece x 8 1 0 8                                        # X by formula (about 2 min)
for r in $(seq 0 7);  do piece pp_$r 8 8 $r 4;  done   # PP, 8 slices (about 13 min)
for r in $(seq 0 31); do piece t_$r 8 32 $r 1; done    # t and p by the shortcut, 32 slices (about 35 min)
python3 sum8.py res8
