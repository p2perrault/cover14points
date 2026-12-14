import FCComp.Trig

/-!
# Trigonometric functions in `Int64` arithmetic

Angles are integers in grid units (`G = 1440·2²⁰` per turn), values of cos and sin are intervals at scale
`2³⁰`. Every function guards the ranges of its inputs at run time and returns a safe value (a valid
but weak bound) when they are out of range, so that all operations in the guarded branches are exact.
Float proposals (`acosProp`, `atanProp`, square roots) are verified with integer arithmetic.
-/

namespace FourteenCover.C64
open FourteenCover.C (Iv cosTab)

abbrev I := Int64

def S : I := 1073741824
def FG : I := 1509949440
def Q4 : I := 377487360
def BW : I := 1048576
def B31 : I := 2147483648
def HS : I := 536870912
def HBW : I := 524288
def HFG : I := 754974720
def C27 : I := 134217728

@[inline] def ceilShr (a k : I) : I := -((-a) >>> k)
@[inline] def inB (a B : I) : Bool := decide (-B < a) && decide (a < B)
@[inline] def toI (x : Int) : I := Int64.ofInt x

structure Iv64 where
  lo : I
  hi : I

@[inline] def ivMul30 (a b : Iv64) : Iv64 :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨(min (min p1 p2) (min p3 p4)) >>> 30, ceilShr (max (max p1 p2) (max p3 p4)) 30⟩

def wideCos : Iv64 := ⟨-S - 8, S + 8⟩

/-- The table entry is a small integer. -/
@[inline] def small (x : Int) : Bool := decide (-2147483648 < x) && decide (x < 2147483648)

/-- `cos(φ + e)` from enclosures `c`, `s` of `cos φ`, `sin φ` and the small angle `e = 2πj/G`
(`0 ≤ j < 256`). -/
def cosQcore (j : I) (c s : Iv) : Iv64 :=
  let el := ((j * 4685082) >>> 20) - 1
  let eh := ((j * 4685083) >>> 20) + 2
  let cc := ivMul30 ⟨toI c.lo, toI c.hi⟩ ⟨S - 1, S⟩
  let ss := ivMul30 ⟨toI s.lo, toI s.hi⟩ ⟨max el 0, eh⟩
  ⟨cc.lo - ss.hi, cc.hi - ss.lo⟩

/-- `2³⁰ cos(2πK/G)` for `0 ≤ K ≤ Q4`. -/
def cosQ (K : I) : Iv64 :=
  if !(decide (0 ≤ K) && decide (K ≤ Q4)) then wideCos else
  let k := K >>> 8
  let c := cosTab[k.toNat]!
  let s := cosTab[1474560 - k.toNat]!
  if !(small c.lo && small c.hi && small s.lo && small s.hi) then wideCos else
  cosQcore (K - k * 256) c s

/-- Reduction of `K` (`|K| < 4G`) to `[0, G)`. -/
@[inline] def redG (K : I) : I :=
  let r := K + 4 * FG
  let r := if r < 4 * FG then r else r - 4 * FG
  let r := if r < 2 * FG then r else r - 2 * FG
  if r < FG then r else r - FG

/-- Negation of an enclosure of `2³⁰ cos` (clamped to `[−S−8, S+8]`). -/
@[inline] def negC (v : Iv64) : Iv64 := ⟨-(min v.hi (S + 8)), -(max v.lo (-S - 8))⟩

/-- `2³⁰ cos(2πK/G)` for `|K| < 4G`. -/
def cosF (K : I) : Iv64 :=
  if !(inB K (4 * FG)) then wideCos else
  let r := redG K
  if r ≤ Q4 then cosQ r
  else if r ≤ 2 * Q4 then negC (cosQ (2 * Q4 - r))
  else if r ≤ 3 * Q4 then negC (cosQ (r - 2 * Q4))
  else cosQ (FG - r)

def sinF (K : I) : Iv64 := cosF (Q4 - K)

/-! ### Float proposals (not trusted) -/

/-- `Int64 → Float` without going through `Int`. -/
@[inline] def i64F (x : I) : Float :=
  if 0 ≤ x then x.toUInt64.toFloat else -((-x).toUInt64.toFloat)

def fromFloat (t : Float) : I :=
  Int64.ofNat (Float.floor (t + 17179869184.0)).toUInt64.toNat - 17179869184

def acosProp (c : I) : I :=
  let x := (i64F c) / 1073741824.0
  let x := if x > 1.0 then 1.0 else if x < -1.0 then -1.0 else x
  fromFloat (Float.acos x * (1509949440.0 / 6.283185307179586))

def offs : List I := [1, 3, 16, 128, 1024, 8192, 65536, 524288]

/-- Grid angle `K ∈ [0, 2Q4]` with `2πK/G ≤ arccos(c/2³⁰)`. -/
def acosLo (c : I) : I :=
  if S ≤ c then 0 else
  let K0 := acosProp c
  match offs.find? (fun o => let K := min (K0 - o) (2 * Q4); decide (0 ≤ K) && decide (c ≤ (cosF K).lo)) with
  | some o => min (K0 - o) (2 * Q4)
  | none => 0

/-- Grid angle `K ∈ [0, 2Q4]` with `arccos(c/2³⁰) ≤ 2πK/G`. -/
def acosHi (c : I) : I :=
  if c ≤ -S then 2 * Q4 else
  let K0 := acosProp c
  match offs.find? (fun o => let K := max (K0 + 1 + o) 0; decide (K ≤ 2 * Q4) && decide ((cosF K).hi ≤ c)) with
  | some o => max (K0 + 1 + o) 0
  | none => 2 * Q4

/-- `s ≥ 0` with `s² ≤ n` (for `0 ≤ n < 2⁶²`). -/
def isqrtLo (n : I) : I :=
  if !(decide (0 ≤ n) && decide (n < 4611686018427387904)) then 0 else
  let s := fromFloat (Float.sqrt (i64F n))
  let s := max (min s 2147483647) 0
  if s * s ≤ n then (if (s + 1) * (s + 1) ≤ n then s + 1 else s)
  else if 0 ≤ s - 1 ∧ (s - 1) * (s - 1) ≤ n then s - 1 else 0

/-- `s` with `n ≤ s²` (for `0 ≤ n < 2⁶²`; else a huge value). -/
def isqrtHi (n : I) : I :=
  if !(decide (0 ≤ n) && decide (n < 4611686018427387904)) then 2147483648 else
  let s := fromFloat (Float.sqrt (i64F n))
  let s := max (min s 2147483646) 0
  if n ≤ s * s then (if 0 ≤ s - 1 ∧ n ≤ (s - 1) * (s - 1) then s - 1 else s)
  else if n ≤ (s + 1) * (s + 1) then s + 1 else 2147483648

/-! ### Arguments -/

/-- `arg(x + iy) − φ_K ∈ [0, π/2)`, certified (`|x|, |y| < 2³¹`). -/
def argGe (x y K : I) : Bool :=
  if !(inB x B31 && inB y B31 && inB K (3 * FG)) then false else
  let c := cosF K
  let s := sinF K
  if !(inB c.lo B31 && inB c.hi B31 && inB s.lo B31 && inB s.hi B31) then false else
  let cyl := if 0 ≤ y then c.lo * y else c.hi * y
  let sxh := if 0 ≤ x then s.hi * x else s.lo * x
  let cxl := if 0 ≤ x then c.lo * x else c.hi * x
  let syl := if 0 ≤ y then s.lo * y else s.hi * y
  decide (0 ≤ cyl - sxh) && decide (0 < cxl + syl)

/-- `arg(x + iy) − φ_K ∈ (−π/2, 0]`, certified. -/
def argLe (x y K : I) : Bool :=
  if !(inB x B31 && inB y B31 && inB K (3 * FG)) then false else
  let c := cosF K
  let s := sinF K
  if !(inB c.lo B31 && inB c.hi B31 && inB s.lo B31 && inB s.hi B31) then false else
  let cyh := if 0 ≤ y then c.hi * y else c.lo * y
  let sxl := if 0 ≤ x then s.lo * x else s.hi * x
  let cxl := if 0 ≤ x then c.lo * x else c.hi * x
  let syl := if 0 ≤ y then s.lo * y else s.hi * y
  decide (cyh - sxl ≤ 0) && decide (0 < cxl + syl)

def atanProp (x y : I) : I :=
  fromFloat (Float.atan2 (i64F y) (i64F x) * (1509949440.0 / 6.283185307179586))

def aoffs : List I := [1, 4, 32, 256, 2048]

def argPt (x y : I) : Option (I × I) :=
  let K0 := atanProp x y
  match aoffs.find? (fun o => argGe x y (K0 - o)), aoffs.find? (fun o => argLe x y (K0 + o)) with
  | some a, some b =>
    let Kl := K0 - a
    let Kh := K0 + b
    if Kl ≤ Kh ∧ Kh - Kl < Q4 then some (Kl, Kh) else none
  | _, _ => none

/-- The two extreme corners of a box not containing `0` (and whether arguments must be unwrapped
around `π`). -/
def pickCorners (x0 x1 y0 y1 : I) : Option ((I × I) × (I × I) × Bool) :=
  if 0 < x0 then some ((if 0 ≤ y0 then (x1, y0) else (x0, y0)), (if 0 < y1 then (x0, y1) else (x1, y1)), false)
  else if x1 < 0 then some ((if 0 < y1 then (x1, y1) else (x0, y1)), (if y0 < 0 then (x1, y0) else (x0, y0)), true)
  else if 0 < y0 then some ((x1, y0), (x0, y0), false)
  else if y1 < 0 then some ((x0, y1), (x1, y1), false)
  else none

/-- Arguments of two corners combined into an interval. -/
def argPair (a b : I × I) (wrap : Bool) : Option (I × I) :=
  match argPt a.1 a.2, argPt b.1 b.2 with
  | some (al, _), some (_, bh) =>
    let al := if wrap && decide (al < 0) then al + FG else al
    let bh := if wrap && decide (bh < 0) then bh + FG else bh
    if al ≤ bh ∧ bh - al < Q4 then some (al, bh) else none
  | _, _ => none

/-- Arg range (grid units) of a box not containing `0`, from its two extreme corners. -/
def argBox (x0 x1 y0 y1 : I) : Option (I × I) :=
  match pickCorners x0 x1 y0 y1 with
  | none => none
  | some (a, b, wrap) => argPair a b wrap

end FourteenCover.C64
