# FourteenCover: working notes (keep up to date — survives context compaction)

Goal (user request, 9 Dec 2026): a Lean proof that any 14 points in the plane can be covered by
disjoint unit disks ("do not stop until you reach the proof"). Paper: /home/claude/work/pub/paper14/
cover14points.tex (Sections 2–9). Reference C verification: /home/claude/work/pub/cover14points/fourteen
(test copy built in /tmp/repotest/fourteen).

Toolchain: Lean v4.15.0 + Mathlib v4.15.0. `.lake/packages` is a symlink to TwelveCover's (Mathlib built).
Build: `./build.sh FourteenCover.File` (log /tmp/fcbuild.log). Machine: 2 cores, 7 GB RAM.

## Plan (milestones)
1. Conditional theorem: ≤14 points coverable, assuming KeyIneq (𝒯 ≤ t* for triangles, sides < 52).
   Files: Certificate, Functions, PairBound (polar formula n points + pair bound), Average (rotation
   averages, ordered triples, criterion), Split (components), Main.
2. KeyIneq from computable facts: a(I) on radius intervals, overlap bounds on vertex boxes, box cover.
3. Test-point part (M) of a(I): exact arcs (disjoint disks), `Circle.lean` of TwelveCover.
4. Direction part (K) of a(I): K-cell bounds (Lemma 9.6, supporting lines) + G-invariance of K +
   sweeps; polar cells near 0 (maybe extended to |x| < 0.35 to avoid the arc engine for small r).
5. Overlap bounds (M part with arcs; K part via level-set formula if needed — experiment E1).
Computation: Lean checker with exact Int arithmetic, run with `native_decide` (axiom Lean.ofReduceBool).
Benchmarks: Int ops ~2-3 ns if no `>>>`/`%` on Int and values < 2^62; Int64 4x faster.

## Certificate in Lean
Prices `priceTab` (Nat, scaled 2^40, rounded DOWN from binary64), bins of π/720 of the fold angle;
888 test points `testData` (i, j, W): point 0.035(i + j/2, (√3/2) j), weight W/2^40 (6 rotations of
each of 148 classes; reflection invariant). P0 = (π/60)·sumPriceN/2^40 + sumWN/2^40,
sumPriceN = 4345347233571, sumWN = 150534788808. P0 − 13/6·0.1240464 − c14 ≈ 1.7726e-7.

## Lessons (Lean)
* Never let the elaborator unfold `rho` by defeq: compose measurability with
  `have h := f.comp g; simpa only [Function.comp_def] using h` (direct `exact f.comp g` times out).
* `measurable_fst/snd` have *implicit* measurable-space args: give expected types (use `fun_prop`).
* `MeasurableSet {p | A ∨ B}`: prove with `rw [Set.setOf_or]` and `.union` in a separate `have`.
* Big list literals: `set_option maxHeartbeats 0 in` before the docstring; `decide` on them needs
  `set_option maxRecDepth 100000 in`. Data-dependent defs (`prB`, `yPt`, `wY`) are `@[irreducible]`.
* Index test points by `TY := Fin testData.length` and `testData.get i` (avoid `[i]` bound proofs).

## Status
* Generic layer (copied from TwelveCover, namespace FourteenCover): Imports, Lattice, Rotation, Basic,
  Fold, FoldInt (folding for interval-integrable g), HalfInt, RegBasic, Voronoi, Polar, LossIdentity
  (n points, `cn n`). DONE.
* Certificate.lean (price, test points, P0, ∫ϖ, Σμ) DONE. Functions.lean (K, M, f, K2, M2, f2, Ω,
  measurability, bounds) DONE.
* Experiment E1 (C code, overlap stage with M-only engine): log /tmp/e1_monly.log.

## Milestone 1 DONE (10 Dec 2026, ~01:40)
`FourteenCover.fourteen_points_of_key : KeyIneq → ∀ S : Finset ℂ, S.card ≤ 14 → ∃ C, ...` with axioms
[propext, Classical.choice, Quot.sound]. Files: Certificate, Functions, PairBound, Average, Split.
KeyIneq (Average.lean): ∀ P Q S distinct, sides < 52:
  2 (Abar‖Q−P‖ + Abar‖S−Q‖ + Abar‖S−P‖) − (Obar (Q−P) (S−P) + Obar (P−Q) (S−Q) + Obar (P−S) (Q−S)) ≤ tstar
Abar r = avgRot ffun r; Obar v w = (2π)⁻¹ ∫₀^{2π} Omega (rot α v) (rot α w); Omega = f v + f w − f2 v w.

## Experiment E1 result: M-only overlaps do NOT suffice (failures grow under bisection) → K overlaps
(level-set formula, Lemma 9.4) are needed.

## Design analysis for KeyIneq (10 Dec, after Milestone 1)
Facts measured (float, e2m certificate, pool of 5699 triangles /tmp/nok, scripts there):
* T(P,Q,S) = 2ΣA − ΣObar = Σ_apex f̄2(v,w)  (each side occurs at two apexes).
* Exact pool max T = 0.12128 vs t* = 0.12405: slack 0.0028 (LP equalised many triangles at the max).
* "first order + M-only overlaps" (V_nok, exact floats): fails only for 46 pool triangles, all with
  max side < 4; slack for max side >= 4: 0.00113 (worst [2, 4.773, 4.773]), >= 8: 0.0031, >= 12: 0.0071.
  => K overlaps needed only for small triangles (C pipeline: ~9k of 614k boxes needed K engines).
* No-K-overlap LP (any certificate of this family): best 0.0730 < c14 = 0.07507 -> K overlaps essential.
  Test-points-only certificate (prices 0): value 0. Pair LP upper bound 0.0822 (e2m 0.0811).
* C first-order bounds a(I) exceed A(r) by 1.1-1.4e-4 (r<4, w=5e-4) and 1.8-2.1e-4 (r>=4, w=1e-3);
  M part error ~4e-5. Arc engine for K at mid r: ~1-2 s per interval in C and only 2.3e-4 accurate
  (errors: theta 0.27*dtheta, r-width 0.18*w, levels ~5e-5 at 80) -> NOT viable for r >= 0.3;
  the K table (torus cells 2^-14, envelope of tangent lines, second order in theta) + sweeps is needed.
* testData is invariant under conj and rot60 (checked) -> f, f2 are D6-invariant; Obar depends only on
  |v|, |w| and |angle(v,w)|.
DECISION: port the C pipeline (fourteen/src: rigcore.h, rig14.c, ktab.c, tribb2.c, pipeline14.py):
  (1) trig tables (cos at k/2^21 turn, fine grid 2^-30 turn), "propose with Float, verify with Int";
  (2) arc-list algebra (integer arcs on the 2^30 grid: merge, complement, shift, intersect, measure);
  (3) M first-order by inner arcs (disjoint disks -> sum, no merge);
  (4) K table: cell bound = ∫ over uncovered θ of max(0, cap, ḡ_λ) with ḡ_λ = p+1/2 − d_lo²/(8cos²dist(θ,Ψ_λ)),
      each concave piece ≤ kinked tangent at subcell midpoint (sec² convexity via MVT on tan),
      ∫ convex ≤ trapezoid on any partition; covered arcs via acos(d_hi/2);
  (5) sweeps over 1/12 circle with p6m invariance of K (lattice coords make F = {0<=b<=a, 2a+b<=1}
      rational and the point group integral); polar table near lattice points;
  (6) K arc engine (level sets) for r<=0.3 first order and for K overlaps; M overlaps;
  (7) triangle B&B (sorted sides, apex angle ranges) proving KeyIneq.

## Computational layer (10 Dec): lessons and layout
* Lean `Int` is a small scalar only for |n| < 2^31 (LEAN_MAX_SMALL_INT = INT_MAX); larger values are GMP
  bigints (~50x slower: 220-280 ns/iteration vs 4.8 ns for Int64 in a test loop). => hot code in Int64.
* Int64 in Lean 4.15 = BitVec 64 ops (add/sub/mul/sdiv/sshiftRight', slt/sle). No SInt lemmas; we use
  BitVec.toInt_add/sub/mul/neg (bmod), sshiftRight_eq, Int.shiftRight_eq_div_pow. Library:
  FourteenCover/I64.lean (toInt_add/sub/mul/neg under range, lt_iff, le_iff, toInt_max/min, toInt_ofInt,
  toInt_ofNat, toInt_shiftRight). Avoid `<<<` and Int64 `/`,`%` in checked code (use * and >>>).
* Performance rules: no polymorphic containers (Prod/Option/Array) of Int64 in hot loops (boxing);
  no `for` loops with several mutable vars; write tail-recursive functions with Int64 arguments.
* Style: every function guards its input ranges at run time and returns a SAFE fallback (valid weak
  bound) otherwise => soundness lemmas are local, no global range analysis. Float only as proposals
  (acos, atan2, sqrt), always verified with integers (offset for Float->Int: 2^34, not 2^62!).
* Separate lean_lib `FCComp` (core only, precompileModules := true) so that native code builds fast;
  Mathlib proofs in `FourteenCover` reason about the FCComp definitions.
Files: FCComp/CertData (data, core), FCComp/Trig (Int: base tables, rotIter, tabA/tabB via
Array.ofFn, cosEnt, cosTab: 2^30 cos(πk/2949120), k ≤ 1474560), FCComp/Trig64 (Int64: cosQ, cosF, sinF,
acosLo/Hi, isqrtLo/Hi, argGe/Le, argPt, argBox), FCComp/KTab (prices, cap lines, sec²/κ tables,
LamI/mkLam/lamBox, lamLn, envE, integ4, covFull/U/V, actLines, segC, sumSeg, kcellRaw).
Angle grid: G = 1440·2^20 units per turn (price bins of 0.25° = 2^20 units, exact segments).
K cell bound benchmark (Bench/KBench4, lake exe kbench4 row count): 110-190 µs/cell (C: 93 µs);
agrees with the C ktab values (differences ≤ 2e-5, slightly larger: NSC=1, uniform 4-point trapezoid).
77.5M cells (N=16384) ≈ 3.7 h on one core; N=8192 (19.4M cells) ≈ 1 h.
* Proof lessons (Int64 layer): kernel "deep recursion" when one proof has many `have`s with big
  terms => split into small lemmas (e.g. cosQcore_has + cosQ_has). Lookups in `Array.ofFn` tables:
  `rw [tab_eq, getElem!_def, Array.getElem?_ofFn]; simp only [h, dite_true]` (never `simp` the table:
  it evaluates it and runs out of memory). Int64 constants: `show (S - 1).toInt = ... from rfl`.
  `unfold T at *; omega` for range side goals. Has64 v σ x := v.lo.toInt ≤ σ x ≤ v.hi.toInt.
* DONE: TrigTab.lean (cosTab_has), Trig64P.lean (ivMul30_has/bounds, small_angle, cosQcore_has, cosQ_has).

## Dec 10: full computational pipeline in Lean (FCComp) + branch-and-bound proof

* FCComp/Arcs.lean (Int arithmetic): diskArcs, dirArcs, family (lattice enumeration by rows), arc lists
  (addArc, coalesce, mergeArcs via List.mergeSort, compl, shiftL, interM = |A|+|B|-|A∪B|).
  Validated against C rig14 (single M, single K small r, pairs M and K): agreement to 1e-8.
* FCComp/Engine.lean: singleM, singleK, sideM/sideK (per-side data), ovlM, ovlK, ovlGamma (gamma
  sub-intervals 0.0002 turn), pairsRun.
* FCComp/KSweep.lean (Int64): table (cells meeting F + margin D=24, UInt32 in ByteArray, UNK marker),
  dilation, polar table (983 rings of 8192 units, 512 sectors of 245760 grid units), exact folding of a
  lattice-coordinate centre, sweep with piece angles multiples of 256 (cosTab lookups), ring maxima.
  Validated vs C at N=2048 (within 1e-5, Lean slightly tighter).
* FCComp/Check.lean: base intervals (rMu in millionths), aM/aKarc/aKsweep at scale 2^35, gammaRange,
  engines [(0,1),(2^19,12),(2^18,20),(2^17,40)], per-side caches (lists), bbG (branch and bound with
  overlaps, splitting the widest side), bbCheck slices.
* FourteenCover/BB.lean: COMPLETE proof that KeyIneq follows from FOValid av (first-order values),
  OvlSpec (overlap bounds of apexP), and bbCheck on slices covering all largest sides.
* Table build N=16384 running in /home/claude/lean/tab16k (fodriver table, 64 chunks, 2 procs).

## Dec 11: soundness proofs of the engines (Lean files, all compile, no sorry)
DiskSem (cMinBox/cMaxCorners), DiskArcs (diskArcs/dirArcs/argBoxZ specs), FamSem (family_spec),
Symm (rot π/3, conj invariance of KIntegrand etc.), AngleMeas, TestPts (blocks of 6 rotations),
MPart (singleM_sound), TrigBnd (cosF bounds), KPart (DirData, level sets), KLayer (singleKArc_bound),
KFirst (singleK_sound: avgRot Kfun r ≤ 24π·singleK r1 r2 65536 nlev/(G²·nlev·2^40)).
FO values run (old code-identical binary): /home/claude/lean/fo/foA.txt (k<600), foB.txt (k≥600),
lines "k aM aK ms"; restart from last k if killed (`fodriver fo 13 /home/claude/lean/tab16k 64 k0 k1 out`).
Final plan: av literal from foA/foB; native_decide checks (1) ∀k, aM k + aK k ≤ av[k] (ONE call for
k ≥ 600: the table is built inside, ~4 h), (2) bbCheck slices. Code changes must be RESULT-IDENTICAL
(e.g. rewrite `for` loops as folds in the same order) or the FO run must be redone.
TODO: KTab soundness (kcellRaw, kpolarRaw), KSweep soundness, overlap soundness (OvlSpec), assembly.
* LESSON (Dec 11): `omega` in a big proof context can blow up MEMORY (process killed, exit 137): it
  case-splits on every max/min/div/Nat-sub hypothesis in context. In long proofs use `linarith`, or
  `clear` hyps, or move arithmetic to standalone lemmas. Also avoid `rfl`/`norm_num` on `Int.toNat 23`
  (use `mulShr_lit`). Never let tactics see `sec2A`-like big tables (generalize them).
* LESSON: never let `exact`/defeq compare a concrete table constant (capLn, capOnArr, sec2A …) with its
  definition: it evaluates `List.range 1440` → recursion/memory blowup. Use `have e : capLn = … := rfl;
  rw [e]` and then explicit lemma arguments. Use `(ulimit -v 4000000; lake env lean …)` when testing.
* Dec 13: KCellMath, KCellInt, KTabSpec, KLine (lamLn), KCap (capLnF), KLam (mkLam, lamBoxG,
  cell_terms), KSeg (segC, kcellRaw_spec: K(x) ≤ π·kcellRaw/(754974720·2³¹) on a cell) — all proved.
  Code refactors (result-identical): lamTail, capLnCore, covArc, pushOpt, capArrOf/capArr, saturating
  kapHiA, argBox range guard. LESSONS: avoid `unfold` of defs with `decide` on Int64 or matches on table
  lookups inside big contexts (use case lemmas / `generalize`); avoid nlinarith/positivity near
  teMaxZ/Rinv/prc (generalize them first).
  NEXT: kpolarRaw spec, KSweep soundness (table build, dilation, fold, sweep), overlaps, assembly.
* LESSON (Dec 13): `omega` side goals in a big context containing many `toNat`/`min`/`max`/`/` terms
  blow up memory (case splits over all hypotheses) → collect the arithmetic in a small standalone
  lemma (`rect_args`, `cell_idx`) and apply it. `nlinarith` in big contexts can time out at `whnf`.
* Dec 13 (later): KTable (byte tables, dilation), KSym (K symmetries, folding, D6, angles),
  KLookup (cartMax_spec, polarMax_spec), KPiece (pieceMax_spec), KSweepSpec (sweepK_spec),
  KSweepFO (aKsweep_spec: avgRot Kfun s ≤ aKsweep k / 2³⁵) — all proved.
  Code refactors (result-identical, checked on 9 samples with fosample): Nat byte packing,
  structural dilation loops, guards (ac/bc range, polar sector qb ≤ qa, argBox range), polarJ,
  pieceCentre, s3lo/s3hi, pieceTail, pieceEps.
  FO run complete: foA (0..599), foB (600..31838), foB2 (31839..53453), foB3 (53454..55999).
  LESSON: deep proof terms (many `have`s + rewriting a huge goal) → "(kernel) deep recursion";
  split big code functions (pieceTail/pieceEps) so each proof sees a small goal.
  NEXT: FOValid assembly (aM, aKarc conversions), native_decide checks, overlaps (OvlSpec).

## Dec 13 (afternoon): overlap interface proved; final assembly prepared
* OvlSym (conjugation: conjCheck by native_decide in FCComp.Sym; Mfun/M2fun/K2fun/Omega/Obar conj-invariant),
  OvlM (ovlM_sound: M part of the overlap via J2 per representative), OvlK (D2 identity, lower layer
  cake, ev_first_ge, ev_level_le, FK2_ge per direction, Fubini + 6-fold reduction, ovlK_sound),
  OvlData (levelsCheck: 0 < tloL, thiL ≤ 2^31 for all bins and nlev ∈ {12,20,40}, native_decide),
  BBN (OvlSpecN: OvlSpec restricted to boxes below NB; bbG_soundN, keyIneq_ofN),
  OvlFinal (Obar_split, ovlTot_le), OvlSpecProof (side30_spec, gammaRange_spec, ovlGamma_le,
  angle_rep, conj_rep, apex_core, **ovlSpecN_holds : OvlSpecN**). Axioms: propext, choice,
  Quot.sound, Lean.ofReduceBool. No sorry.
* Main.lean: keyIneq_holds, fourteen_points (needs FORun, FOValidProof olean, BBS slices).
* BB slices: FourteenCover/BBS/Snn.lean (`bbCheck avData (2000n) (2000n+1999) = true`, native_decide),
  slice [2000,3999] took ~12 min CPU in bbtest (ok=true). Main uses BBRun (bbAll) — switch to the
  per-slice files (bbSlices_ok from the 28 theorems) if the slices are used.
* LESSONS: `∫ x in a..b, f x + g` parses the `+ g` INTO the integrand (parenthesize!);
  `congr 2` on `ite` goes into the condition (use explicit `have e : (if ..) = (if ..)`);
  native_decide needs the checked function in a precompiled FCComp module and `lake build`;
  Decidable/BEq instance mismatch (instBEqProd vs instBEqOfDecidableEq) → use `decide (l.Perm l')`.
* FOValidProof takes > 30 min CPU to compile (2.2 GB) — let it run (nohup lake build).
* (Dec 13 evening) LESSON: `lake build` passes `--load-dynlib` for every precompiled FCComp module
  imported (transitively); loading a dynlib runs the module initializers, which evaluate the closed
  terms extracted by the compiler — e.g. `buildTable g13 2` inside `foCheck` — so compiling ANY file
  that imports FCComp.FOCheck with `lake build` recomputes the tables (hours). Compile such proof
  files with `lake env lean ... -o X.olean -i X.ilean` (no dynlibs): FOValidProof takes 6 s that way.
* LESSON: `lean -j N` gives N−1 task workers to the elaborator's `Task.spawn` (the elaborator itself
  occupies one; `-j 1` deadlocks on `Task.get`). FORun was run manually with `-j 3` (2 workers):
  295 min wall, 469 min CPU; `foCheck avData = true` established (FORun.olean, 20:02).
* LESSON: background processes die when the turn ends (container restart); keep the turn alive
  (poll with sleeps < 10 min) during long runs. Autogroup scheduling ignores `nice` across sessions:
  `echo 19 > /proc/<pid>/autogroup` to deprioritize.
