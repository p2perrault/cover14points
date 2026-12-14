#!/bin/bash
# Full build of the proof of `FourteenCover.fourteen_points` (Lean 4.15.0 + Mathlib).
# The evaluated checks dominate: ~2.5 h CPU for the branch-and-bound slices, ~8 h CPU (~5 h on two
# cores) for the first-order check.
set -e
export PATH=$HOME/.elan/toolchains/lean-v4.15.0/bin:$PATH
cd "$(dirname "$0")"
L=.lake/build/lib
# 1. all proofs, the computational library (compiled), and the 28 branch-and-bound slices
lake build FourteenCover.OvlSpecProof FourteenCover.Split FCComp.FOCheck FCComp.BBRun \
  $(for i in $(seq 0 27); do printf "FourteenCover.BBS.S%02d " $i; done)
# 2. the first-order check `foCheck avData = true` (native_decide; -j 3 gives two task workers)
DYN=""
for m in Trig Trig64 CertData Arcs Engine KTab KSweep Check FOData FOCheck; do
  DYN="$DYN --load-dynlib=$L/libFCComp-$m-1.so"
done
lake env lean -j 3 -DautoImplicit=false FourteenCover/FORun.lean -R . \
  -o $L/FourteenCover/FORun.olean -i $L/FourteenCover/FORun.ilean $DYN
# 3. files importing FCComp.FOCheck are compiled WITHOUT the dynlibs (their initializers would
#    evaluate the closed table terms of `foCheck` again)
for f in FOValidProof Main; do
  lake env lean -DautoImplicit=false FourteenCover/$f.lean -R . \
    -o $L/FourteenCover/$f.olean -i $L/FourteenCover/$f.ilean
done
# 4. the statement and its axioms
lake env lean FourteenCover/CheckMain.lean
