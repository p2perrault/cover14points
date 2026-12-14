# Any fourteen points in the plane can be covered by disjoint unit disks — Lean 4 proof

Lean 4 (v4.15.0) + Mathlib. The main theorem is `FourteenCover.fourteen_points` in
`FourteenCover/Main.lean`:

```lean
theorem fourteen_points (S : Finset ℂ) (hS : S.card ≤ 14) :
    ∃ C : Finset ℂ, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ ‖a - b‖) ∧ ∀ p ∈ S, ∃ a ∈ C, ‖p - a‖ ≤ 1
```

(the centres `C` are at mutual distance at least 2, so the closed unit disks have pairwise disjoint
interiors, and they cover `S`). This is σ₂ ≥ 14 in the notation of https://arxiv.org/pdf/2401.15821.

## Structure

* **Reduction** (`Split.lean`, …): the theorem follows from the key inequality `KeyIneq` on triangles
  (`fourteen_points_of_key`), through the splitting argument and the probabilistic pair bound.
* **Branch and bound** (`BB.lean`, `BBN.lean`): `KeyIneq` follows from
  1. `FOValid av` — valid first-order bounds `A(s) ≤ av[k]/2³⁵` on 56000 base intervals,
  2. `OvlSpecN` — validity of the overlap lower bounds `apexP` of the four engines,
  3. `bbCheck av c0 c1 = true` on slices covering all largest sides (`keyIneq_ofN`).
* **First-order bounds** (`MPart`, `KPart`, `KLayer`, `KFirst`, `KTable`, `KSym`, `KLookup`, `KPiece`,
  `KSweepSpec`, `KSweepFO`, `FOValidProof`): `foValid_of_check : foCheck av = true → FOValid av`.
* **Overlaps** (`OvlSym`, `OvlM`, `OvlK`, `OvlData`, `OvlFinal`, `OvlSpecProof`):
  `ovlSpecN_holds : OvlSpecN` (conjugation symmetry, M part, K part with a lower layer cake, apex
  angles from the law of cosines).
* **Evaluated checks** (`native_decide`, the checkers are Lean programs in `FCComp/`, compiled):
  * `FORun.lean`: `foCheck avData = true` (builds the K table, its dilations and the polar table, and
    checks the 56000 first-order values — several hours);
  * `BBS/S00.lean … S27.lean`: `bbCheck avData (2000 i) (2000 i + 1999) = true`;
  * `OvlSym.lean` (`conjCheck`: the test points are symmetric under conjugation) and `OvlData.lean`
    (`levelsCheck`: ranges of the level radii).

Axioms of the main theorem: `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`
(the last one from `native_decide`). No `sorry`.

## Building

`./build_all.sh` (Lean 4.15.0 toolchain via elan, Mathlib from `lake-manifest.json`). It

1. builds all proofs and the 28 branch-and-bound slices (`lake build`, ≈ 2.5 h CPU for the slices);
2. runs the first-order check `FORun.lean` with `lean -j 3` (two task workers for the
   `Task.spawn`s of the checker; ≈ 8 h CPU, ≈ 5 h on two cores);
3. compiles `FOValidProof.lean` and `Main.lean` *without* loading the computational libraries
   (`lake build` would load them, and their module initializers would evaluate the tables again);
4. prints the statement and the axioms (`CheckMain.lean`):

```
FourteenCover.fourteen_points : ∀ (S : Finset ℂ),
  S.card ≤ 14 → ∃ C, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ ‖a - b‖) ∧ ∀ p ∈ S, ∃ a ∈ C, ‖p - a‖ ≤ 1
'FourteenCover.fourteen_points' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

`Lean.ofReduceBool` is the axiom behind `native_decide`: the evaluated checks are trusted to the
Lean compiler and runtime (the checkers are ordinary Lean functions, exact integer arithmetic).
