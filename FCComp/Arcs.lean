import FCComp.Trig64
import FCComp.CertData

/-!
# Arcs of circles in families of disks (`Int` arithmetic)

Angles are integers in grid units (`G = 1440·2²⁰` per turn); coordinates, radii and cosines are
integers at scale `SC = 2³⁰`. For the circles `C_r` (`r ∈ [r1, r2]`, centred at `0`) and a disk
`D(c, t)` with centre `c` in a box and radius `t ∈ [tlo, thi]`, `diskArcs` gives
* an *inner* arc: its angles `α` satisfy `r e^{iα} ∈ D(c, t)` for all `r, c, t`;
* an *outer* arc: the angles outside it satisfy `|r e^{iα} − c| > t` for all `r, c, t`.
`family` collects these arcs over the translates of the box by the lattice `Λ = {(2m + j, √3 j)}`.
Arc lists are lists of pairs `(a, b)`, `0 ≤ a ≤ b ≤ G`; `mergeArcs` sorts and coalesces them.
-/

namespace FourteenCover.CA
open FourteenCover (testData priceTab)

/-- Grid units per turn. -/
def G : Int := 1509949440
/-- Half a turn. -/
def G2 : Int := 754974720
/-- A quarter turn. -/
def G4 : Int := 377487360
/-- Scale of coordinates and cosines. -/
def SC : Int := 1073741824
/-- `⌊√3 · 2³⁰⌋` and `⌈√3 · 2³⁰⌉`. -/
def S3LO : Int := 1859775393
def S3HI : Int := 1859775394

/-- Ceiling division (`b > 0`). -/
@[inline] def cdivZ (a b : Int) : Int := -((-a) / b)

/-! ### Square roots (Float proposals, verified) -/

def sqrtProp (n : Int) : Int :=
  ((Float.floor (Float.sqrt (Float.ofInt n))).toUInt64.toNat : Int)

/-- `s ≥ 0` with `s² ≤ n`. -/
def isqrtLoZ (n : Int) : Int :=
  if n ≤ 0 then 0 else
  let s := sqrtProp n
  let s := if (s + 1) * (s + 1) ≤ n then s + 1 else s
  let s := if n < s * s then s - 1 else s
  if 0 ≤ s ∧ s * s ≤ n then s else 0

/-- `s ≥ 0` with `n ≤ s²`. -/
def isqrtHiZ (n : Int) : Int :=
  if n ≤ 0 then 0 else
  let s := sqrtProp n + 1
  let s := if 0 ≤ s - 1 ∧ n ≤ (s - 1) * (s - 1) then s - 1 else s
  let s := if s * s < n then s + 1 else s
  if 0 ≤ s ∧ n ≤ s * s then s else n + 1

/-! ### Trigonometry on the grid -/

/-- Enclosure of `2³⁰ cos(2πK/G)`. -/
def cosZ (K : Int) : Int × Int :=
  let v := C64.cosF (Int64.ofInt (K % G))
  (v.lo.toInt, v.hi.toInt)

/-- Enclosure of `2³⁰ sin(2πK/G)`. -/
def sinZ (K : Int) : Int × Int := cosZ (G4 - K)

/-- Grid angle `≤ arccos(c/2³⁰)`. -/
def acosLoZ (c : Int) : Int :=
  if SC ≤ c then 0 else if c ≤ -SC then G2 else (C64.acosLo (Int64.ofInt c)).toInt

/-- Grid angle `≥ arccos(c/2³⁰)`. -/
def acosHiZ (c : Int) : Int :=
  if SC ≤ c then 0 else if c ≤ -SC then G2 else (C64.acosHi (Int64.ofInt c)).toInt

/-- Number of halvings that bring `m ≥ 0` below `2³⁰`. -/
def shiftFor (m : Int) (k : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => k
  | fuel + 1 => if m < 1073741824 then k else shiftFor (m / 2) (k + 1) fuel

/-- Argument range of a box not containing `0` (coordinates scaled down to fit `Int64`). -/
def argBoxZ (x0 x1 y0 y1 : Int) : Option (Int × Int) :=
  let m := max (max x0.natAbs x1.natAbs) (max y0.natAbs y1.natAbs)
  let k := shiftFor (m : Int) 0 64
  let p : Int := (2 : Int) ^ k
  match C64.argBox (Int64.ofInt (x0 / p)) (Int64.ofInt (cdivZ x1 p)) (Int64.ofInt (y0 / p))
      (Int64.ofInt (cdivZ y1 p)) with
  | some (a, b) => some (a.toInt, b.toInt)
  | none => none

/-! ### One disk -/

/-- `2³⁰ (r² + d² − t²)/(2rd)`, rounded up (`r, d > 0`). -/
@[inline] def cUp (r d t : Int) : Int := cdivZ ((r * r + d * d - t * t) * SC) (2 * r * d)
/-- The same, rounded down. -/
@[inline] def cDn (r d t : Int) : Int := ((r * r + d * d - t * t) * SC) / (2 * r * d)

/-- Arcs of one disk: `(inner, outer)`; `0`: none, `1`: the arc `[a, b]`, `2`: the full circle. -/
structure DArc where
  it : Nat
  ia : Int
  ib : Int
  ot : Nat
  oa : Int
  ob : Int

def DArc.none : DArc := ⟨0, 0, 0, 0, 0, 0⟩

/-- Upper bound of `c(r, d, tlo)` over the corners (`none`: no useful bound). -/
def cMaxCorners (r1 r2 dlo dhi tlo : Int) : Option Int :=
  let a := max (cUp r2 dlo tlo) (cUp r2 dhi tlo)
  if 0 < r1 then some (max a (max (cUp r1 dlo tlo) (cUp r1 dhi tlo)))
  else if dhi < tlo then some a else none

/-- `2³⁰ √(1 − t²/x2)`, rounded down (`x2 > t² > 0`; `x2` is a square). -/
@[inline] def critLo2 (x2 t : Int) : Int := isqrtLoZ (((x2 - t * t) * (SC * SC)) / x2)

/-- Lower bound of `c(r, d, thi)` over the box `[r1, r2] × [dlo, dhi]` (`none`: `−∞`).
For fixed `d`, `c` is minimal at an end of `[r1, r2]` or at `r = √(d² − t²)` (value `√(1 − t²/d²)`),
and symmetrically in `d`. -/
def cMinBox (r1 r2 dlo dhi thi : Int) : Option Int :=
  if r1 ≤ 0 ∧ dlo ≤ thi then none else
  let t2 := thi * thi
  -- corners (for `r1 = 0`, `c → +∞` at `r = 0` since `d > thi`)
  let c1 := min (cDn r2 dlo thi) (cDn r2 dhi thi)
  let c2 := if 0 < r1 then min c1 (min (cDn r1 dlo thi) (cDn r1 dhi thi)) else c1
  -- edges `r = r1`, `r = r2` (`d` varies): critical point `d = √(r² − t²)`
  let e1 := if 0 < r1 ∧ thi < r1 ∧ dlo * dlo ≤ r1 * r1 - t2 ∧ r1 * r1 - t2 ≤ dhi * dhi
    then min c2 (critLo2 (r1 * r1) thi) else c2
  let e2 := if thi < r2 ∧ dlo * dlo ≤ r2 * r2 - t2 ∧ r2 * r2 - t2 ≤ dhi * dhi
    then min e1 (critLo2 (r2 * r2) thi) else e1
  -- critical points `r = √(d² − t²) ∈ [r1, r2]` for some `d ∈ [dlo, dhi]`, `d² ≥ max(dlo², r1² + t²)`
  let e3 := if thi < dhi ∧ r1 * r1 + t2 ≤ dhi * dhi ∧ dlo * dlo ≤ r2 * r2 + t2
    then min e2 (critLo2 (max (dlo * dlo) (r1 * r1 + t2)) thi) else e2
  some e3

/-- Inner and outer arcs of the circles `C_r`, `r ∈ [r1, r2]`, with a disk of radius `t ∈ [tlo, thi]`
centred in the box `[x0, x1] × [y0, y1]`. -/
def diskArcs (r1 r2 x0 x1 y0 y1 tlo thi : Int) (wi wo : Bool) : DArc :=
  let dx := if 0 < x0 then x0 else if x1 < 0 then -x1 else 0
  let dy := if 0 < y0 then y0 else if y1 < 0 then -y1 else 0
  let dlo := isqrtLoZ (dx * dx + dy * dy)
  let mx := max x0.natAbs x1.natAbs
  let my := max y0.natAbs y1.natAbs
  let dhi := isqrtHiZ ((mx * mx + my * my : Nat) : Int)
  if dhi + thi < r1 then DArc.none else          -- the disk lies inside the inner circle
  if r2 + thi < dlo then DArc.none else          -- the disk lies outside the outer circle
  if dlo ≤ 0 then
    -- the box touches the centre
    if wi && decide (r2 + dhi ≤ tlo) then ⟨2, 0, 0, 2, 0, 0⟩ else ⟨0, 0, 0, if wo then 2 else 0, 0, 0⟩
  else
  match argBoxZ x0 x1 y0 y1 with
  | none => ⟨0, 0, 0, if wo then 2 else 0, 0, 0⟩
  | some (plo, phi) =>
    let inner : Nat × Int × Int :=
      if !wi then (0, 0, 0) else
      if r2 + dhi ≤ tlo then (2, 0, 0) else
      match cMaxCorners r1 r2 dlo dhi tlo with
      | none => (0, 0, 0)
      | some cm =>
        if SC < cm then (0, 0, 0) else
        if cm ≤ -SC then (2, 0, 0) else
        let be := acosLoZ cm
        if phi - be < plo + be then (1, phi - be, plo + be) else (0, 0, 0)
    let outer : Nat × Int × Int :=
      if !wo then (0, 0, 0) else
      match cMinBox r1 r2 dlo dhi thi with
      | none => (2, 0, 0)
      | some cm =>
        if cm ≤ -SC then (2, 0, 0) else
        let be := acosHiZ cm
        if G ≤ (phi + be) - (plo - be) then (2, 0, 0) else (1, plo - be, phi + be)
    ⟨inner.1, inner.2.1, inner.2.2, outer.1, outer.2.1, outer.2.2⟩

/-! ### Arc lists -/

abbrev ArcL := List (Int × Int)

/-- Add the arc `[lo, hi]` (`lo < hi`), reduced modulo `G`. -/
def addArc (lo hi : Int) (acc : ArcL) : ArcL :=
  if G ≤ hi - lo then (0, G) :: acc else
  let k := lo / G
  let a := lo - k * G
  let b := hi - k * G
  if b ≤ G then (a, b) :: acc else (a, G) :: (0, b - G) :: acc

/-- Coalesce a list sorted by left ends. -/
def coalesce : ArcL → ArcL
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if b.1 ≤ a.2 then coalesce ((a.1, max a.2 b.2) :: rest) else a :: coalesce (b :: rest)
termination_by l => l.length

def arcLe (a b : Int × Int) : Bool := decide (a.1 ≤ b.1)

/-- Sorted, disjoint union. -/
def mergeArcs (l : ArcL) : ArcL := coalesce (l.mergeSort arcLe)

/-- Total length. -/
def measure : ArcL → Int
  | [] => 0
  | a :: rest => (a.2 - a.1) + measure rest

/-- Gaps of a merged list in `[0, G]`. -/
def complFrom (p : Int) : ArcL → ArcL
  | [] => if p < G then [(p, G)] else []
  | a :: rest => if p < a.1 then (p, a.1) :: complFrom a.2 rest else complFrom a.2 rest

def compl (l : ArcL) : ArcL := complFrom 0 l

/-- Shift by `−γ` for every `γ ∈ [g0, g1]`: points in the shifted arcs for all `γ` (`grow = false`) or
for some `γ` (`grow = true`). The result is merged. -/
def shiftL (l : ArcL) (g0 g1 : Int) (grow : Bool) : ArcL :=
  mergeArcs (l.foldr (fun a acc =>
    let lo := if grow then a.1 - g1 else a.1 - g0
    let hi := if grow then a.2 - g0 else a.2 - g1
    if lo ≤ hi then addArc lo hi acc else acc) [])

/-- Measure of the intersection of two merged lists: `|A| + |B| − |A ∪ B|`. -/
def interM (A B : ArcL) : Int := measure A + measure B - measure (coalesce (List.merge A B arcLe))

/-! ### Families of disks -/

/-- Result of `family`: inner and outer arc lists (`none`: the full circle). -/
structure Fam where
  inner : Option ArcL
  outer : Option ArcL

/-- Exact arcs of the disk `D(t u_θ, t)`, `θ ∈ [th0, th1]`, `t ∈ [tlo, thi]` (the `λ = 0` disk of a
direction family): `|r e^{iα} − t u_θ|² ≤ t²  ⟺  cos(α − θ) ≥ r/(2t)`. -/
def dirArcs (r1 r2 tlo thi th0 th1 : Int) (wi wo : Bool) : DArc :=
  let inner : Nat × Int × Int :=
    if !wi then (0, 0, 0) else
    let cm := cdivZ (r2 * SC) (2 * tlo)
    if SC < cm then (0, 0, 0) else
    let be := acosLoZ cm
    if th1 - be < th0 + be then (1, th1 - be, th0 + be) else (0, 0, 0)
  let outer : Nat × Int × Int :=
    if !wo then (0, 0, 0) else
    let cm := (r1 * SC) / (2 * thi)
    if SC < cm then (0, 0, 0) else
    let be := acosHiZ cm
    if G ≤ (th1 + be) - (th0 - be) then (2, 0, 0) else (1, th0 - be, th1 + be)
  ⟨inner.1, inner.2.1, inner.2.2, outer.1, outer.2.1, outer.2.2⟩

/-- Process the lattice translates `(2m + j, √3 j)`, `m ∈ [m, m + n)`, of row `j`. -/
def famRow (r1 r2 x0 x1 yy0 yy1 tlo thi j : Int) (wi wo : Bool) (dir : Option (Int × Int))
    (m : Int) (n : Nat) (ins outs : Option ArcL) : Option ArcL × Option ArcL :=
  match n with
  | 0 => (ins, outs)
  | n + 1 =>
    let lx := 2 * m + j
    let d := match dir with
      | some (th0, th1) =>
        if j == 0 && m == 0 then dirArcs r1 r2 tlo thi th0 th1 wi wo
        else diskArcs r1 r2 (x0 + lx * SC) (x1 + lx * SC) yy0 yy1 tlo thi wi wo
      | none => diskArcs r1 r2 (x0 + lx * SC) (x1 + lx * SC) yy0 yy1 tlo thi wi wo
    let ins := match ins with
      | none => none
      | some l => if d.it == 2 then none else if d.it == 1 then some (addArc d.ia d.ib l) else some l
    let outs := match outs with
      | none => none
      | some l => if d.ot == 2 then none else if d.ot == 1 then some (addArc d.oa d.ob l) else some l
    famRow r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir (m + 1) n ins outs

/-- `m`-ranges of row `j` whose disks may meet the annulus `Ri ≤ |z| ≤ Ro`. -/
def rowRanges (x0 x1 yy0 yy1 Ro Ri j : Int) : List (Int × Int) :=
  let ymin := if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0
  let ymax : Int := max yy0.natAbs yy1.natAbs
  let Xo := isqrtHiZ (Ro * Ro - ymin * ymin)
  let lo0 := (-Xo - x1 - j * SC) / (2 * SC) - 1
  let hi1 := cdivZ (Xo - x0 - j * SC) (2 * SC) + 1
  if ymax < Ri then
    let Xi := isqrtLoZ (Ri * Ri - ymax * ymax)
    let hi0 := cdivZ (-Xi - x0 - j * SC) (2 * SC) + 1
    let lo1 := (Xi - x1 - j * SC) / (2 * SC) - 1
    if lo1 ≤ hi0 then [(lo0, hi1)] else [(lo0, hi0), (lo1, hi1)]
  else [(lo0, hi1)]

/-- Rows `j ∈ [j, j + n)`. -/
def famRows (r1 r2 x0 x1 y0 y1 tlo thi Ro Ri : Int) (wi wo : Bool) (dir : Option (Int × Int))
    (j : Int) (n : Nat) (ins outs : Option ArcL) : Option ArcL × Option ArcL :=
  match n with
  | 0 => (ins, outs)
  | n + 1 =>
    let yy0 := y0 + (if 0 ≤ j then j * S3LO else j * S3HI)
    let yy1 := y1 + (if 0 ≤ j then j * S3HI else j * S3LO)
    let res :=
      if Ro < yy0 ∨ yy1 < -Ro then (ins, outs) else
      (rowRanges x0 x1 yy0 yy1 Ro Ri j).foldl (fun (acc : Option ArcL × Option ArcL) (rg : Int × Int) =>
        famRow r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir rg.1 (rg.2 - rg.1 + 1).toNat acc.1 acc.2) (ins, outs)
    famRows r1 r2 x0 x1 y0 y1 tlo thi Ro Ri wi wo dir (j + 1) n res.1 res.2

/-- Arcs of the family of disks `D(c + λ, t)`, `λ ∈ Λ`, `c ∈ [x0, x1] × [y0, y1]`, `t ∈ [tlo, thi]`,
for the circles `C_r`, `r ∈ [r1, r2]`. `dir = some (th0, th1)`: direction family, the `λ = 0` disk is
`D(t u_θ, t)` with `θ ∈ [th0, th1]` (treated exactly). Inner lists: `none` = full circle; outer lists:
`none` = full circle. Not requested lists are trivial (`some []` inner, `none` outer). -/
def family (r1 r2 x0 x1 y0 y1 tlo thi : Int) (wi wo : Bool) (dir : Option (Int × Int)) : Fam :=
  let Ro := r2 + thi + 1
  let Ri := max (r1 - thi - 1) 0
  let j0 := (-Ro - y1) / S3LO - 1
  let j1 := cdivZ (Ro - y0) S3LO + 1
  let res := famRows r1 r2 x0 x1 y0 y1 tlo thi Ro Ri wi wo dir j0 (j1 - j0 + 1).toNat (some []) (some [])
  ⟨if wi then res.1.map mergeArcs else some [], if wo then res.2.map mergeArcs else none⟩

end FourteenCover.CA
