import FCComp.Engine
import FCComp.KSweep

/-!
# First-order bounds on the base intervals and the branch and bound over triangles

Base intervals: `[r_k, r_{k+1}]`, `r_k = k/2000` (`k ≤ 8000`), `r_k = 4 + (k − 8000)/1000` (`k ≥ 8000`),
`k < 56000`. All values below are integers at scale `2³⁵` (upper bounds for first-order bounds,
lower bounds for overlaps).
-/

namespace FourteenCover.CK
open FourteenCover.CA
open FourteenCover.C64 (TGeom sweepK)

def NB : Nat := 56000

/-- Left end of the base interval `k`, in millionths. -/
def rMu (k : Nat) : Int := if k ≤ 8000 then 500 * (k : Int) else 4000000 + 1000 * ((k : Int) - 8000)

@[inline] def lo30 (m : Int) : Int := (m * SC) / 1000000
@[inline] def hi30 (m : Int) : Int := cdivZ (m * SC) 1000000
@[inline] def lo27 (m : Int) : Int := (m * 134217728) / 1000000
@[inline] def hi27 (m : Int) : Int := cdivZ (m * 134217728) 1000000

def P35 : Int := 34359738368
/-- `π ≤ πHi / 10¹⁵`. -/
def piHi : Int := 3141592653589794
def E15 : Int := 1000000000000000

/-- M part of the first-order bound of interval `k` (scale `2³⁵`). -/
def aM (k : Nat) : Int := cdivZ (singleM (lo30 (rMu k)) (hi30 (rMu (k + 1)))) (32 * G)

/-- K part, arc engine (`r ≤ 0.3`). -/
def aKarc (k : Nat) : Int :=
  cdivZ (24 * piHi * singleK (lo30 (rMu k)) (hi30 (rMu (k + 1))) 65536 80) (G * G * 80 * 32 * E15)

/-- K part, table sweep. -/
def aKsweep (g : TGeom) (DT PT RM : ByteArray) (W : Int64) (k : Nat) : Int :=
  cdivZ (3 * piHi * sweepK g DT PT RM W (lo27 (rMu k)) (hi27 (rMu (k + 1))) * P35) (G * G * E15)

/-! ### Triangle boxes -/

/-- `t* = 0.1240464`: `U ≤ t*` iff `10⁷ U ≤ 1240464 · 2³⁵`. -/
@[inline] def leT (U : Int) : Bool := decide (10000000 * U ≤ 1240464 * P35)

/-- Apex angle range (grid units) between sides `x`, `y` (scale `2³⁰`) opposite `z`. -/
def gammaRange (x0 x1 y0 y1 z0 z1 : Int) : Int × Int :=
  if x0 ≤ 0 ∨ y0 ≤ 0 then (0, G2) else
  let lo := match cMaxCorners x0 x1 y0 y1 z0 with
    | none => 0
    | some c => if SC ≤ c then 0 else acosLoZ c
  let hi := match cMinBox x0 x1 y0 y1 z1 with
    | none => G2
    | some c => acosHiZ c
  (lo, hi)

/-- Engines `(step, nlev)`: M part only, then K parts of increasing resolution. -/
def engines : List (Int × Int) := [(0, 1), (524288, 12), (262144, 20), (131072, 40)]

/-- Caches of per-side data. -/
structure Cache where
  m : List ((Nat × Nat) × List (Int × Option ArcL))
  k : List ((Nat × Nat × Int × Int) × List KArc)

def Cache.empty : Cache := ⟨[], []⟩

def side30 (i0 i1 : Nat) : Int × Int := (lo30 (rMu i0), hi30 (rMu (i1 + 1)))

def getM (c : Cache) (i0 i1 : Nat) : List (Int × Option ArcL) × Cache :=
  match c.m.find? (fun e => e.1 == (i0, i1)) with
  | some e => (e.2, c)
  | none =>
    let s := side30 i0 i1
    let d := sideM s.1 s.2
    (d, { c with m := ((i0, i1), d) :: c.m })

def getK (c : Cache) (i0 i1 : Nat) (step nlev : Int) : List KArc × Cache :=
  if step ≤ 0 then ([], c) else
  match c.k.find? (fun e => e.1 == (i0, i1, step, nlev)) with
  | some e => (e.2, c)
  | none =>
    let s := side30 i0 i1
    let d := sideK s.1 s.2 step nlev
    (d, { c with k := ((i0, i1, step, nlev), d) :: c.k })

/-- Overlap lower bound of one apex (scale `2³⁵`) with engine `(step, nlev)`. -/
def apexO (c : Cache) (x y z : Nat × Nat) (step nlev : Int) : Int × Cache :=
  let sx := side30 x.1 x.2
  let sy := side30 y.1 y.2
  let sz := side30 z.1 z.2
  let gr := gammaRange sx.1 sx.2 sy.1 sy.2 sz.1 sz.2
  let r1 := getM c x.1 x.2
  let r2 := getM r1.2 y.1 y.2
  let r3 := getK r2.2 x.1 x.2 step nlev
  let r4 := getK r3.2 y.1 y.2 step nlev
  (ovlGamma r1.1 r2.1 r3.1 r4.1 nlev gr.1 gr.2 / (32 * nlev * G * G * E15), r4.2)

end FourteenCover.CK

namespace FourteenCover.CK
open FourteenCover.CA

/-! ### The checked version (no statistics) -/

/-- Width of a side range (millionths). -/
@[inline] def wid (i0 i1 : Nat) : Int := rMu (i1 + 1) - rMu i0

/-- Engines tried in turn: `true` if some engine certifies the box. -/
def tryEng (c : Cache) (U : Int) (a b cc : Nat × Nat) : List (Int × Int) → Bool × Cache
  | [] => (false, c)
  | e :: rest =>
    let r1 := apexO c a b cc e.1 e.2
    let r2 := apexO r1.2 a cc b e.1 e.2
    let r3 := apexO r2.2 b cc a e.1 e.2
    if leT (U - r1.1 - r2.1 - r3.1) then (true, r3.2) else tryEng r3.2 U a b cc rest

/-- The engines, if the box is small enough. -/
def tryBox (c : Cache) (U : Int) (a b cc : Nat × Nat) (small : Bool) : Bool × Cache :=
  if small then tryEng c U a b cc engines else (false, c)

/-- `max a[i..i+n)` (with `acc`). -/
def rangeMaxAux (a : Array Int) (i : Nat) (n : Nat) (acc : Int) : Int :=
  match n with
  | 0 => acc
  | n + 1 => rangeMaxAux a (i + 1) n (max acc a[i]!)

/-- `max a[i..j]`. -/
def rangeMax (a : Array Int) (i j : Nat) : Int := rangeMaxAux a i (j + 1 - i) a[i]!

/-- The branch and bound over the triangle boxes (index ranges of the sorted sides `a ≤ b ≤ c`). -/
def bbG (av : Array Int) (wstop : Int) (fuel : Nat) (c : Cache) (a0 a1 b0 b1 c0 c1 : Nat) :
    Bool × Cache :=
  match fuel with
  | 0 => (false, c)
  | fuel + 1 =>
    if b1 < a0 || c1 < b0 then (true, c) else
    let b0 := max b0 a0
    let c0 := max c0 b0
    let a1 := min a1 b1
    let b1 := min b1 c1
    if a1 < a0 || b1 < b0 || c1 < c0 then (true, c) else
    if rMu (a1 + 1) + rMu (b1 + 1) < rMu c0 then (true, c) else
    let U := 2 * (rangeMax av a0 a1 + rangeMax av b0 b1 + rangeMax av c0 c1)
    if leT U then (true, c) else
    let wa := wid a0 a1
    let wb := wid b0 b1
    let wc := wid c0 c1
    let small := (a0 == a1 || wa ≤ wstop) && (b0 == b1 || wb ≤ wstop) && (c0 == c1 || wc ≤ wstop)
    match tryBox c U (a0, a1) (b0, b1) (c0, c1) small with
    | (true, c) => (true, c)
    | (false, c) =>
    let sa := if a0 < a1 then wa else -1
    let sb := if b0 < b1 then wb else -1
    let sc := if c0 < c1 then wc else -1
    if sa < 0 && sb < 0 && sc < 0 then (false, c)
    else if sb ≤ sa && sc ≤ sa then
      let m := (a0 + a1) / 2
      match bbG av wstop fuel c a0 m b0 b1 c0 c1 with
      | (false, c) => (false, c)
      | (true, c) => bbG av wstop fuel c (m + 1) a1 b0 b1 c0 c1
    else if sc ≤ sb then
      let m := (b0 + b1) / 2
      match bbG av wstop fuel c a0 a1 b0 m c0 c1 with
      | (false, c) => (false, c)
      | (true, c) => bbG av wstop fuel c a0 a1 (m + 1) b1 c0 c1
    else
      let m := (c0 + c1) / 2
      match bbG av wstop fuel c a0 a1 b0 b1 c0 m with
      | (false, c) => (false, c)
      | (true, c) => bbG av wstop fuel c a0 a1 b0 b1 (m + 1) c1

/-- The check of the slice `c ∈ [c0, c1]` of the largest side, for the first-order table `a`. -/
def bbCheck (a : Array Int) (c0 c1 : Nat) : Bool :=
  a.size == NB && (bbG a 8000 400 Cache.empty 0 (NB - 1) 0 (NB - 1) c0 c1).1

end FourteenCover.CK
