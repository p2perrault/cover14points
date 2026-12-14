import FCComp.Trig64
import FCComp.CertData

/-!
# The cell bound for `K` (`Int64` arithmetic)

For a cell `[x0, x1] × [y0, y1]` (Cartesian, scale `2²⁷`) and a lattice vector `λ`, `d = v + λ` lies in
a box; `d2lo ≤ |d|²` (scale `2³⁰`), `[plo, phi]` contains `arg d` (grid units). On the price segment `k`
(`θ ∈ [k BW, (k+1) BW]`, constant price `p`), the integrand of `K` is at most
  `max(0, cap(θ), max_λ min(p, ḡ_λ(θ)))`,  `ḡ_λ = p + 1/2 − d2lo/(8 cos² dist(θ, [plo, phi]))`,
and it vanishes on the certainly covered arcs `|θ − arg d| ≤ arccos(dhi/2)`. Each concave piece is
bounded by a kinked tangent line at the midpoint `m` of the segment; the envelope is convex and its
integral is bounded by trapezoids on four sub-intervals.
-/

namespace FourteenCover.C64
open FourteenCover (priceTab)
open FourteenCover.C (cdiv)

/-! ### Prices and the cap -/

/-- Price upper bounds at scale `2³⁰`. -/
def prH : Array Int := (priceTab.map fun (p : Nat) => cdiv (Int.ofNat p) 1024).toArray
def prI : Array I := prH.map toI
@[inline] def prc (b : Nat) : Int := prH[b]!

/-- Upper bound of `2³⁰ √(1 + 2 p_b)`. -/
def teB (b : Nat) : Int := (isqrtHi (toI ((1073741824 + 2 * prc b) * 1073741824))).toInt
def teMaxZ : Int := (List.range 120).foldl (fun m b => max m (teB b)) 0

/-- The cap `p + 1/2 − sec²(φ)/2` may be positive on bin `b`. -/
def capOnF (b : Nat) : Bool :=
  let c := (cosF (Int64.ofNat b * BW)).hi.toInt
  decide (1073741824 * 1073741824 * 1073741824 < c * c * (1073741824 + 2 * prc b))
def capOnArr : Array Bool := (List.range 120).toArray.map capOnF

/-- Segment `k` of the circle (`0 ≤ k < 1440`): fold increasing?, price bin, reference direction. -/
structure SegInfo where
  inc : Bool
  bin : Nat
  ref : Int

def segInfo (k : Nat) : SegInfo :=
  let q6 := k % 240
  let p6 := k / 240
  if q6 < 120 then ⟨true, q6, ((p6 * 240 : Nat) : Int) * 1048576⟩
  else ⟨false, 239 - q6, (((p6 + 1) * 240 : Nat) : Int) * 1048576⟩

/-- `π/720` (one price bin, radians) at scale `2³⁰`. -/
def BWRLO : I := 4685082
def BWRHI : I := 4685083

/-- A kinked line: `A + ⌈q · |θ − m| / 2¹⁸⌉` with `q = qlo` left of `m`, `qhi` right of `m`. -/
structure LnI where
  A : I
  qlo : I
  qhi : I
  capP : Bool

@[inline] def LnI.val (l : LnI) (m θ : I) : I :=
  if θ < m then l.A + ceilShr (l.qlo * (m - θ)) 18 else l.A + ceilShr (l.qhi * (θ - m)) 18

def constLn (p : I) : LnI := ⟨p, 0, 0, false⟩

/-- The cap line at fold angle `f` (grid units) of the midpoint, price `p` (scale `2³⁰`); `inc`: the
fold angle increases with `θ`. -/
def capLnCore (inc : Bool) (p : Int) (f : Int) : Option LnI :=
  let c := cosF (toI f)
  let s := sinF (toI f)
  let cl := c.lo.toInt
  let ch := c.hi.toInt
  let sl := s.lo.toInt
  let sh := s.hi.toInt
  if cl ≤ 0 then some (constLn (toI p)) else
  let S : Int := 1073741824
  let xl := S * S / ch
  let xh := cdiv (S * S) cl
  let sec2lo := xl * xl / S
  let A := p + S / 2 - sec2lo / 2
  -- κ = sin φ / cos³ φ ∈ [kl, kh] (scale S); slope of the cap per bin: ∓ κ · (π/720)
  let kl := max sl 0 * xl / S * xl / S * xl / S
  let kh := cdiv (cdiv (cdiv (max sh 0 * xh) S * xh) S * xh) S
  let gl := kl * 4685082 / S
  let gh := cdiv (kh * 4685083) S
  -- per quarter bin
  let (qlo, qhi) : Int × Int := if inc then (cdiv gh 4, cdiv (-gl) 4) else (cdiv (-gl) 4, cdiv gh 4)
  if -2147483648 < A ∧ A < 2147483648 ∧ -2147483648 < qlo ∧ qlo < 2147483648 ∧ -2147483648 < qhi ∧ qhi < 2147483648
  then some ⟨toI A, toI qlo, toI qhi, false⟩
  else some (constLn (toI p))

/-- The cap line on segment `k` (tangent pair at the midpoint), if the cap may be positive there. -/
def capLnF (k : Nat) : Option LnI :=
  let si := segInfo k
  if !capOnArr[si.bin]! then none else
  let m : Int := (k : Int) * 1048576 + 524288
  capLnCore si.inc (prc si.bin) (if si.inc then m - si.ref else si.ref - m)

def capLn : Array (Option LnI) := (List.range 1440).toArray.map capLnF

/-! ### Tables of `sec²` and `sin/cos³` (step 1024 grid units, up to 89.5°) -/

def NDT : Nat := 366592

/-- `2²⁰ sec²(del)` lower bound at `del = 1024 i`. -/
def sec2T (i : Nat) : Int :=
  let c := (cosF (Int64.ofNat i * 1024)).hi.toInt
  if c ≤ 0 then 0 else
  let y := 1125899906842624 / c
  y * y / 1048576

/-- `2²⁰ sin/cos³` lower bound at `del = 1024 i`. -/
def kapLoT (i : Nat) : Int :=
  let K := Int64.ofNat i * 1024
  let c := (cosF K).hi.toInt
  let s := max (sinF K).lo.toInt 0
  if c ≤ 0 then 0 else
  let y := 1125899906842624 / c
  s * y / 1073741824 * y / 1048576 * y / 1048576

/-- `2²⁰ sin/cos³` upper bound at `del = 1024 (i + 1)`. -/
def kapHiT (i : Nat) : Int :=
  let K := Int64.ofNat (i + 1) * 1024
  let c := (cosF K).lo.toInt
  let s := max (sinF K).hi.toInt 0
  if c ≤ 0 then 4611686018427387904 else
  let y := cdiv 1125899906842624 c
  cdiv (cdiv (cdiv (s * y) 1073741824 * y) 1048576 * y) 1048576

def sec2A : Array I := Array.ofFn (n := NDT) fun i => toI (sec2T i.1)
def kapLoA : Array I := Array.ofFn (n := NDT) fun i => toI (kapLoT i.1)
/-- Saturating conversion (for upper bounds). -/
@[inline] def toIsat (x : Int) : I := if x < 4611686018427387904 then toI x else 4611686018427387904

def kapHiA : Array I := Array.ofFn (n := NDT) fun i => toIsat (kapHiT i.1)

/-! ### Lattice terms -/

def S3LO27 : I := 232471924
def S3HI27 : I := 232471925
/-- `2·teMax` at scale `2²⁷` (upper bound) and `R ≤ 2⁶⁰/(2 teMax₃₀)`. -/
def teMax27x2 : I := toI (2 * cdiv teMaxZ 8)
def Rinv : I := toI (1152921504606846976 / (2 * teMaxZ))

structure LamI where
  ok : Bool
  d2lo : I
  plo : I
  phi : I
  hasCov : Bool
  ca : I
  cb : I
  hasWin : Bool
  always : Bool
  w0 : I
  w1 : I

@[inline] def iabs (a : I) : I := if a < 0 then -a else a

/-- Normalise an arc `[a, b]` (`a < b`, `b − a < G`, `|a| < 3G`) to `0 ≤ a < G`. -/
def normArc (a b : I) : I × I :=
  let a' := if a < 0 then (if a < -FG then a + 2 * FG else a + FG) else (if a < FG then a else if a < 2 * FG then a - FG else a - 2 * FG)
  (a', b + (a' - a))

/-- The covered arc `|θ − arg d| ≤ arccos(dhi/2)` of an argument range `[pl, ph]`. -/
def covArc (pl ph dhi : I) : Bool × I × I :=
  if dhi < 2 * C27 then
    let be := acosLo (4 * dhi)
    if ph - be < pl + be then let r := normArc (ph - be) (pl + be); (true, r.1, r.2) else (false, 0, 0)
  else (false, 0, 0)

/-- The term data from `|d|² ≥ dlo2` (scale `2⁵⁴`), `dlo ≤ |d| ≤ dhi` (scale `2²⁷`) and an argument
range (`none`: unknown). `none`: the term is irrelevant (`|d| ≥ 2 teMax`). -/
def mkLamCore (dlo2 dlo dhi : I) (ar : Option (I × I)) : Option LamI :=
  if teMax27x2 ≤ dlo then none else
  let d2lo := dlo2 >>> 24
  match ar with
  | none => some ⟨false, d2lo, 0, 0, false, 0, 0, true, true, 0, 0⟩
  | some (pl, ph) =>
    if !(decide (-FG ≤ pl) && decide (ph < 2 * FG)) then some ⟨false, d2lo, 0, 0, false, 0, 0, true, true, 0, 0⟩ else
    -- covered arc: |θ − arg d| ≤ arccos(dhi/2) for all points of the box
    let cv := covArc pl ph dhi
    -- window where ḡ may be positive: |θ − arg d| ≤ arccos(dlo/(2 teMax))
    let A := acosHi (((dlo * 8) * Rinv) >>> 30)
    let w := normArc (pl - A) (ph + A)
    some ⟨true, d2lo, pl, ph, cv.1, cv.2.1, cv.2.2, true, decide (FG ≤ (ph + A) - (pl - A)), w.1, w.2⟩

def mkLam (a0 a1 b0 b1 : I) : Option LamI :=
  if !(inB a0 1518500249 && inB a1 1518500249 && inB b0 1518500249 && inB b1 1518500249) then
    some ⟨false, 0, 0, 0, false, 0, 0, true, true, 0, 0⟩ else
  let dx := if 0 < a0 then a0 else if a1 < 0 then -a1 else 0
  let dy := if 0 < b0 then b0 else if b1 < 0 then -b1 else 0
  let dlo2 := dx * dx + dy * dy
  let dlo := isqrtLo dlo2
  let mx := max (iabs a0) (iabs a1)
  let my := max (iabs b0) (iabs b1)
  let dhi := isqrtHi (mx * mx + my * my)
  mkLamCore dlo2 dlo dhi (if 0 < dlo then argBox a0 a1 b0 b1 else none)

/-- The lattice offsets `(n, m)`, `n ∈ [-2, 2]`, `m ∈ [-3, 3]` (as indices `nn = n + 2`, `mm = m + 3`). -/
def lamIdx : List (Nat × Nat) := (List.range 5).flatMap fun nn => (List.range 7).map fun mm => (nn, mm)

/-- The data of one lattice term. -/
@[inline] def lamTerm (x0 x1 y0 y1 : I) (nm : Nat × Nat) : Option LamI :=
  let n : I := Int64.ofNat nm.1 - 2
  let m : I := Int64.ofNat nm.2 - 3
  let lx := (2 * m + n) * C27
  let b0 := y0 + (if 0 ≤ n then n * S3LO27 else n * S3HI27)
  let b1 := y1 + (if 0 ≤ n then n * S3HI27 else n * S3LO27)
  mkLam (x0 + lx) (x1 + lx) b0 b1

/-- Push an optional term. -/
@[inline] def pushOpt (out : Array LamI) : Option LamI → Array LamI
  | some l => out.push l
  | none => out

def lamBoxG (x0 x1 y0 y1 : I) (skip0 : Bool) : Array LamI :=
  lamIdx.foldl (fun out nm =>
    if !(skip0 && nm.1 == 2 && nm.2 == 3) then pushOpt out (lamTerm x0 x1 y0 y1 nm) else out) #[]

def lamBox (x0 x1 y0 y1 : I) : Array LamI := lamBoxG x0 x1 y0 y1 false

@[inline] def wrapd (d : I) : I :=
  let r := if 0 ≤ d ∧ d < FG then d else if -FG ≤ d ∧ d < 0 then d + FG else if FG ≤ d ∧ d < 2 * FG then d - FG else d + 2 * FG
  if HFG < r then r - FG else r

/-- `⌊a·b/2ᵏ⌋` for `|a| < 2³³`, `0 ≤ b < 2⁴⁴`, `22 ≤ k < 64` (exact, without overflow). -/
@[inline] def mulShr (a b k : I) : I :=
  let bh := b >>> 22
  let bl := b - bh * 4194304
  (a * bh + ((a * bl) >>> 22)) >>> (k - 22)

/-- `⌈a·b/2ᵏ⌉` under the same conditions. -/
@[inline] def mulShrC (a b k : I) : I := -(mulShr (-a) b k)

/-- The λ line once the side (`sg`: `m` right of the window centre arc) and distance `del` are known. -/
def lamTail (p : I) (l : LamI) (del : I) (sg : Bool) : Option LnI :=
  if !(decide (0 ≤ del) && decide (del < 1073741824)) then some (constLn p) else
  let i := (del >>> 10).toNat
  -- constant bound on the segment (the distance to the window centre is ≥ del − BW/2)
  let i0 := min (i - 512) (NDT - 513)
  let s0 := sec2A[i0]!
  if !(decide (0 ≤ s0) && decide (s0 < 17592186044416)) then some (constLn p) else
  let Ac := p + HS - mulShr l.d2lo s0 23
  if Ac ≤ 0 then none else
  if NDT ≤ i then some ⟨Ac, 0, 0, true⟩ else
  let sec2 := sec2A[i]!
  let kl := kapLoA[i]!
  let kh := kapHiA[i]!
  if !(decide (0 ≤ sec2) && decide (sec2 < 17592186044416) && decide (0 ≤ kl) && decide (0 ≤ kh)
       && decide (kh < 17592186044416)) then some ⟨Ac, 0, 0, true⟩ else
  let A := p + HS - mulShr l.d2lo sec2 23
  -- slope per quarter bin at scale S: d2lo · (π/720) · κ / 2⁵⁴ (κ at scale 2²⁰)
  let gl := mulShr (mulShr l.d2lo BWRLO 24) kl 30
  let gh := mulShrC (mulShrC l.d2lo BWRHI 24) kh 30
  if !(inB A 2147483648 && inB gl 2147483648 && inB gh 2147483648) then some ⟨Ac, 0, 0, true⟩ else
  if sg then some ⟨A, gh, -gl, true⟩ else some ⟨A, -gl, gh, true⟩

/-- The λ line on a segment with midpoint `m` (`none`: the line is `≤ 0` on the segment). -/
def lamLn (p m : I) (l : LamI) : Option LnI :=
  if !l.ok then some (constLn p) else
  if !(decide (0 ≤ l.d2lo) && decide (l.d2lo < 8589934592)) then some (constLn p) else
  let e1 := wrapd (m - l.phi)
  let e2 := wrapd (l.plo - m)
  if e1 ≤ 0 ∧ e2 ≤ 0 then some ⟨p + HS - (l.d2lo >>> 3), 0, 0, true⟩ else
  if e2 ≤ 0 ∨ (0 < e1 ∧ e1 ≤ e2) then lamTail p l e1 true else lamTail p l e2 false

/-- Envelope at the left (`left = true`) or right end of a sub-interval `[t0, t1]`. -/
def envE (ls : Array LnI) (p m t0 t1 : I) (left : Bool) (i : Nat) (acc : I) : I :=
  if h : i < ls.size then
    let l := ls[i]
    let a := l.val m t0
    let b := l.val m t1
    let c := l.capP && decide (2 * p < a + b)
    let x := if c then p else if left then a else b
    envE ls p m t0 t1 left (i + 1) (max acc x)
  else acc
termination_by ls.size - i

/-- Twice the trapezoid bound over `[u, v]` with four sub-intervals. -/
def integ4 (p m u v : I) (ls : Array LnI) (t : Nat) (acc : I) : I :=
  if t < 4 then
    let ti : I := Int64.ofNat t
    let t0 := u + (((v - u) * ti) >>> 2)
    let t1 := u + (((v - u) * (ti + 1)) >>> 2)
    let e0 := envE ls p m t0 t1 true 0 0
    let e1 := envE ls p m t0 t1 false 0 0
    integ4 p m u v ls (t + 1) (acc + (t1 - t0) * (e0 + e1))
  else acc

@[inline] def meetsSeg (l : LamI) (sa sb : I) : Bool :=
  l.always || (decide (l.w0 ≤ sb) && decide (sa ≤ l.w1)) || decide (sa + FG ≤ l.w1)

/-- Some covered arc contains the whole segment. -/
def covFull (L : Array LamI) (sa sb : I) (i : Nat) : Bool :=
  if h : i < L.size then
    let l := L[i]
    (l.hasCov && ((decide (l.ca ≤ sa) && decide (sb ≤ l.cb)) || (decide (l.ca - FG ≤ sa) && decide (sb ≤ l.cb - FG))))
      || covFull L sa sb (i + 1)
  else false
termination_by L.size - i

/-- Left end of the possibly uncovered part (covered prefixes removed). -/
def covU (L : Array LamI) (sa sb : I) (i : Nat) (u : I) : I :=
  if h : i < L.size then
    let l := L[i]
    let u := if l.hasCov && decide (l.ca ≤ sa) && decide (sa < l.cb) then max u l.cb else u
    let u := if l.hasCov && decide (l.ca - FG ≤ sa) && decide (sa < l.cb - FG) then max u (l.cb - FG) else u
    covU L sa sb (i + 1) u
  else u
termination_by L.size - i

/-- Right end of the possibly uncovered part (covered suffixes removed). -/
def covV (L : Array LamI) (sa sb : I) (i : Nat) (v : I) : I :=
  if h : i < L.size then
    let l := L[i]
    let v := if l.hasCov && decide (l.ca < sb) && decide (sb ≤ l.cb) then min v l.ca else v
    let v := if l.hasCov && decide (l.ca - FG < sb) && decide (sb ≤ l.cb - FG) then min v (l.ca - FG) else v
    covV L sa sb (i + 1) v
  else v
termination_by L.size - i

/-- Lines of the active lattice terms on a segment. -/
def actLines (L : Array LamI) (p m sa sb : I) (i : Nat) (ls : Array LnI) : Array LnI :=
  if h : i < L.size then
    let l := L[i]
    actLines L p m sa sb (i + 1) (if l.hasWin && meetsSeg l sa sb then
      (match lamLn p m l with | some ln => ls.push ln | none => ls) else ls)
  else ls
termination_by L.size - i

/-- An optional line as an array. -/
def capArrOf : Option LnI → Array LnI
  | some cl => #[cl]
  | none => #[]

/-- The cap line of segment `k` as an array. -/
def capArr (k : Nat) : Array LnI := capArrOf capLn[k]!

/-- Contribution of segment `k` (twice the integral bound, grid units × scale `S`). -/
def segC (L : Array LamI) (k : Nat) : I :=
  let sa : I := Int64.ofNat k * BW
  let sb := sa + BW
  if covFull L sa sb 0 then 0 else
  let u := covU L sa sb 0 sa
  let v := covV L sa sb 0 sb
  if v ≤ u then 0 else
  let si := segInfo k
  let p := prI[si.bin]!
  let m := sa + HBW
  let ls := actLines L p m sa sb 0 (capArr k)
  if ls.isEmpty then 0 else
  min (integ4 p m u v ls 0 0) (2 * BW * p)

def sumSeg (L : Array LamI) (k : Nat) (acc : I) : I :=
  if k < 1440 then sumSeg L (k + 1) (acc + segC L k) else acc
termination_by 1440 - k

/-- Upper bound of `2 · (G/2π) · S · K(v)` over the cell (scale-`2²⁷` coordinates). -/
def kcellRaw (x0 x1 y0 y1 : I) : I := sumSeg (lamBox x0 x1 y0 y1) 0 0

/-- `⌊a b / 2³⁰⌋`, `⌈a b / 2³⁰⌉` for `0 ≤ a < 2³³`, `|b| < 2⁴⁴`. -/
@[inline] def mulFl (a b : I) : I := if 0 ≤ b then mulShr a b 30 else -(mulShrC a (-b) 30)
@[inline] def mulCe (a b : I) : I := if 0 ≤ b then mulShrC a b 30 else -(mulShr a (-b) 30)

/-- The same bound over the polar cell `|v| ∈ [p1, p2]`, `arg v ∈ [K1, K2] ⊂ [0, π/6]` (the `λ = 0`
term is exact, the others use the bounding box). -/
def kpolarRaw (p1 p2 K1 K2 : I) : I :=
  let c1 := cosF K1
  let c2 := cosF K2
  let s1 := sinF K1
  let s2 := sinF K2
  let x0 := mulFl p1 c2.lo
  let x1 := mulCe p2 c1.hi
  let y0 := if 0 ≤ s1.lo then mulFl p1 s1.lo else mulFl p2 s1.lo
  let y1 := mulCe p2 s2.hi
  let L := pushOpt (lamBoxG x0 x1 y0 y1 true) (mkLamCore (p1 * p1) p1 p2 (if 0 < p1 then some (K1, K2) else none))
  sumSeg L 0 0

end FourteenCover.C64
