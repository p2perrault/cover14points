import FCComp.Arcs

/-!
# First-order bounds and overlap bounds from arcs

* `singleM r1 r2`: `A_M(r) ≤ singleM r1 r2 / (G · 2⁴⁰)` for `r ∈ [r1, r2]` (radii at scale `2³⁰`);
* `singleK r1 r2 step nlev`: `A_K(r) ≤ 24π · singleK / (G² · nlev · 2⁴⁰)`;
* `pairsRun`: lower bounds of the rotation-averaged overlap for an apex box.
-/

namespace FourteenCover.CA
open FourteenCover (testData priceTab)

/-- Representatives of the rotation classes of the test points (the first of each block of six). -/
def repsOf : List (Int × Int × Nat) → List (Int × Int × Nat)
  | a :: _ :: _ :: _ :: _ :: _ :: rest => a :: repsOf rest
  | _ => []

def reps : List (Int × Int × Nat) := repsOf testData

/-- Box of the test point `0.035 (i + j/2, (√3/2) j)` at scale `2³⁰`. -/
def tpBox (i j : Int) : Int × Int × Int × Int :=
  let ax := 7 * (2 * i + j) * 67108864
  let y0 := if 0 ≤ j then (7 * j * S3LO) / 400 else (7 * j * S3HI) / 400
  let y1 := if 0 ≤ j then cdivZ (7 * j * S3HI) 400 else cdivZ (7 * j * S3LO) 400
  (ax / 25, cdivZ ax 25, y0, y1)

/-- Measure of the inner arcs of a family (`G` if full). -/
def innerMeas (f : Fam) : Int :=
  match f.inner with
  | none => G
  | some l => measure l

/-- `A_M(r) ≤ singleM r1 r2 / (G · 2⁴⁰)`. -/
def singleM (r1 r2 : Int) : Int :=
  reps.foldl (fun acc t =>
    let b := tpBox t.1 t.2.1
    let f := family r1 r2 b.1 b.2.1 b.2.2.1 b.2.2.2 SC SC true false none
    acc + 6 * (t.2.2 : Int) * (G - innerMeas f)) 0

/-- Price of bin `b` (scaled by `2⁴⁰`). -/
def price (b : Nat) : Int := (priceTab.getD b 0 : Int)

/-- Box of `t u_θ`, `θ ∈ [k0, k1] ⊂ [0, π/3]`, `t ∈ [tlo, thi]`. -/
def thetaBox (k0 k1 tlo thi : Int) : Int × Int × Int × Int :=
  let c0 := cosZ k0
  let c1 := cosZ k1
  let s0 := sinZ k0
  let s1 := sinZ k1
  let x0 := (if 0 ≤ c1.1 then tlo * c1.1 else thi * c1.1) / SC
  let x1 := cdivZ (thi * c0.2) SC
  let y0 := (if 0 ≤ s0.1 then tlo * s0.1 else thi * s0.1) / SC
  let y1 := cdivZ (thi * s1.2) SC
  (x0, x1, y0, y1)

/-- `2⁶⁰ (1 + 2s)` for the level `s = p j / nlev` (`p = P/2⁴⁰`), rounded down / up. -/
def t2lo (P j nlev : Int) : Int := 1152921504606846976 + (2 * P * j * 1048576) / nlev
def t2hi (P j nlev : Int) : Int := 1152921504606846976 + cdivZ (2 * P * j * 1048576) nlev

/-- Bins `b` of the fold angle in the `θ`-range `[0, π/6]`, sub-arcs of length `step`. -/
def singleKArc (r1 r2 P nlev k0 k1 : Int) : Int :=
  let ch0 := (cosZ k0).2
  let bx := thetaBox k0 k1 SC SC
  let f := family r1 r2 bx.1 bx.2.1 bx.2.2.1 bx.2.2.2 SC SC true false (some (k0, k1))
  let first := nlev * (G - innerMeas f)
  -- subtracted levels `s_j = p j / nlev`, `j = 1, …, nlev`, while `t_j ≤ h_min`
  let rec go (j : Int) (n : Nat) (acc : Int) : Int :=
    match n with
    | 0 => acc
    | n + 1 =>
      let tlo := isqrtLoZ (t2lo P j nlev)
      let thi := isqrtHiZ (t2hi P j nlev)
      if SC * SC < thi * ch0 then acc else
      let bx := thetaBox k0 k1 tlo thi
      let f := family r1 r2 bx.1 bx.2.1 bx.2.2.1 bx.2.2.2 tlo thi false true (some (k0, k1))
      let mo := match f.outer with
        | none => G
        | some l => measure l
      go (j + 1) n (acc + (G - mo))
  let sub := go 1 nlev.toNat 0
  max 0 (first - sub)

/-- `A_K(r) ≤ 24π · singleK / (G² · nlev · 2⁴⁰)`, `θ`-sub-arcs of `step` grid units
(`step ∣ 2²⁰`). -/
def singleK (r1 r2 step nlev : Int) : Int :=
  let per := 1048576 / step
  (List.range 120).foldl (fun acc b =>
    let P := price b
    (List.range per.toNat).foldl (fun acc (q : Nat) =>
      let k0 := (b : Int) * 1048576 + (q : Int) * step
      acc + step * P * singleKArc r1 r2 P nlev k0 (k0 + step)) acc) 0

/-! ### Overlaps -/

/-- Complement of an outer list (`none` = full circle: empty complement). -/
def holes (o : Option ArcL) : ArcL :=
  match o with
  | none => []
  | some l => compl l

/-- Complement of an inner list (`none` = full: empty). -/
def mayAvoid (i : Option ArcL) : ArcL :=
  match i with
  | none => []
  | some l => compl l

/-- Bin of the fold angle for the `θ`-arc `[k0, k1] ⊂ [0, π/3]`. -/
def binOf (k0 k1 : Int) : Nat :=
  if k1 ≤ 125829120 then (k0 / 1048576).toNat else ((251658240 - k1) / 1048576).toNat

/-- `cos` of the fold angle on `[k0, k1]`: `(lower, upper)` bounds at scale `2³⁰`. -/
def foldCos (k0 k1 : Int) : Int × Int :=
  if k1 ≤ 125829120 then ((cosZ k1).1, (cosZ k0).2) else ((cosZ (251658240 - k0)).1, (cosZ (251658240 - k1)).2)

/-! ### Per-side data for the overlaps -/

/-- M data of one side `r ∈ [r1, r2]`: for each representative, its weight and the arcs where the
point certainly covers it (`none`: never). -/
def sideM (r1 r2 : Int) : List (Int × Option ArcL) :=
  reps.map fun t =>
    let b := tpBox t.1 t.2.1
    let f := family r1 r2 b.1 b.2.1 b.2.2.1 b.2.2.2 SC SC false true none
    ((t.2.2 : Int), f.outer.map compl)

/-- K data of one `θ`-arc: length, price, certainly-covering arcs (`t = 1`), may-avoid arcs of the
levels (`none`: never avoids). -/
structure KArc where
  len : Int
  P : Int
  hol : Option ArcL
  lev : List (Option ArcL)

/-- K data of one side, `θ`-arcs of length `step` in `[0, π/3)`, `nlev` levels. -/
def sideK (r1 r2 step nlev : Int) : List KArc :=
  let na := (251658240 / step).toNat
  (List.range na).map fun (q : Nat) =>
    let k0 := (q : Int) * step
    let k1 := k0 + step
    let P := price (binOf k0 k1)
    let cmin := (foldCos k0 k1).1
    let bx := thetaBox k0 k1 SC SC
    let f := family r1 r2 bx.1 bx.2.1 bx.2.2.1 bx.2.2.2 SC SC false true (some (k0, k1))
    let rec levs (j : Int) (n : Nat) : List (Option ArcL) :=
      match n with
      | 0 => []
      | n + 1 =>
        let tlo := if j = 0 then SC else isqrtLoZ (t2lo P j nlev)
        let thi := if j = 0 then SC else isqrtHiZ (t2hi P j nlev)
        -- `1[h ≥ t] ≤ 1[h_max ≥ t]`, `h_max = 1/cos_min`
        if SC * SC < tlo * cmin then [] else
        let bx := thetaBox k0 k1 tlo thi
        let g := family r1 r2 bx.1 bx.2.1 bx.2.2.1 bx.2.2.2 tlo thi true false (some (k0, k1))
        g.inner.map compl :: levs (j + 1) n
    ⟨step, P, f.outer.map compl, levs 0 nlev.toNat⟩

/-- M part of the overlap for all `γ ∈ [ga, gb]` (scale `G · 2⁴⁰`). -/
def ovlM (s1 s2 : List (Int × Option ArcL)) (ga gb : Int) : Int :=
  match s1, s2 with
  | (w, some n1) :: r1, (_, some n2) :: r2 => 6 * w * interM n1 (shiftL n2 ga gb false) + ovlM r1 r2 ga gb
  | _ :: r1, _ :: r2 => ovlM r1 r2 ga gb
  | _, _ => 0

/-- Upper bound of `|A ∩ (B − γ)|` for some `γ` (`none`: empty). -/
def interUp (a b : Option ArcL) (ga gb : Int) : Int :=
  match a, b with
  | some a, some b => interM a (shiftL b ga gb true)
  | _, _ => 0

/-- K part (scale `G · nlev · 2⁴⁰`, times the arc length). -/
def ovlK (k1 k2 : List KArc) (nlev ga gb : Int) : Int :=
  match k1, k2 with
  | a :: r1, b :: r2 =>
    let first := match a.hol, b.hol with
      | some h1, some h2 => nlev * interM h1 (shiftL h2 ga gb false)
      | _, _ => 0
    let rec subs : List (Option ArcL) → List (Option ArcL) → Int
      | x :: xs, y :: ys => interUp x y ga gb + subs xs ys
      | _, _ => 0
    a.len * a.P * max 0 (first - subs a.lev b.lev) + ovlK r1 r2 nlev ga gb
  | _, _ => 0

/-- `π ≥ πLo / 10¹⁵`. -/
def piLo : Int := 3141592653589793

/-- Lower bound of the overlap, numerator over `nlev · G² · 2⁴⁰ · 10¹⁵`, for all `γ ∈ [ga, gb]`. -/
def ovlTot (m1 m2 : List (Int × Option ArcL)) (k1 k2 : List KArc) (nlev ga gb : Int) : Int :=
  ovlM m1 m2 ga gb * nlev * G * 1000000000000000 + 12 * piLo * ovlK k1 k2 nlev ga gb

/-- Width of the `γ`-sub-intervals (`0.0002` turn). -/
def gmax : Int := 301990

/-- Minimum over the sub-intervals of `[g0, g1]`. -/
def ovlGamma (m1 m2 : List (Int × Option ArcL)) (k1 k2 : List KArc) (nlev g0 g1 : Int) : Int :=
  let nsub := max 1 (min 4096 (cdivZ (g1 - g0) gmax))
  let rec go (u : Nat) (n : Nat) (best : Option Int) : Option Int :=
    match n with
    | 0 => best
    | n + 1 =>
      let ga := g0 + ((g1 - g0) * u) / nsub
      let gb := if n = 0 then g1 else g0 + cdivZ ((g1 - g0) * (u + 1)) nsub
      let v := ovlTot m1 m2 k1 k2 nlev ga gb
      go (u + 1) n (some (match best with | none => v | some b => min b v))
  (go 0 nsub.toNat none).getD 0

/-- Overlap lower bounds (numerators over `nlev · G² · 2⁴⁰ · 10¹⁵`) for the radius intervals
`[r1a, r1b]`, `[r2a, r2b]` and the apex-angle ranges `gs` (grid units). `step = 0`: M part only. -/
def pairsRun (r1a r1b r2a r2b step nlev : Int) (gs : List (Int × Int)) : List Int :=
  let m1 := sideM r1a r1b
  let m2 := sideM r2a r2b
  let k1 := if 0 < step then sideK r1a r1b step nlev else []
  let k2 := if 0 < step then sideK r2a r2b step nlev else []
  gs.map fun g => ovlGamma m1 m2 k1 k2 nlev g.1 g.2

end FourteenCover.CA
