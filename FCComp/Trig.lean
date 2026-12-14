/-!
# Certified trigonometric tables (computational part)

Angles are integers in units of `1/G` turn, `G = 1440·2²⁰` (so that the price bins of `0.25°` are
`2²⁰` units; quarter turn `Q4 = 360·2²⁰`). Values of cos and sin are integer intervals at scale `S = 2³⁰`.

* `cosEnt k` (`k ≤ 1474560`): an interval containing `2³⁰ cos(2π·256k/G)`, built from two base tables
  `cos(i π/2880)`, `cos(j π/2949120)` (`k = 1024 i + j`; rotation recursion at scale `2⁹⁰`, Taylor bounds
  for the base angles, `π` to 20 digits);
The evaluation (`Int64`) is in `Trig64.lean`.
-/

namespace FourteenCover.C

/-- An integer interval `[lo, hi]` (meaning `[lo/sc, hi/sc]` for the scale in use). -/
structure Iv where
  lo : Int
  hi : Int
deriving Repr, Inhabited

/-- Ceiling division (for a positive divisor). -/
@[inline] def cdiv (a b : Int) : Int := -((-a) / b)

@[inline] def min4 (a b c d : Int) : Int := min (min a b) (min c d)
@[inline] def max4 (a b c d : Int) : Int := max (max a b) (max c d)

/-- Product of intervals at scale `sc` (outward rounding). -/
def ivMul (sc : Int) (x y : Iv) : Iv :=
  let p1 := x.lo * y.lo
  let p2 := x.lo * y.hi
  let p3 := x.hi * y.lo
  let p4 := x.hi * y.hi
  ⟨min4 p1 p2 p3 p4 / sc, cdiv (max4 p1 p2 p3 p4) sc⟩

def ivAdd (x y : Iv) : Iv := ⟨x.lo + y.lo, x.hi + y.hi⟩
def ivSub (x y : Iv) : Iv := ⟨x.lo - y.hi, x.hi - y.lo⟩

/-! ### High-precision base tables -/

def HP : Int := 2 ^ 90

/-- Intervals (scale `HP = 2⁹⁰`) for `cos(π/2880)` and `sin(π/2880)`: the Taylor bounds
`1 − x²/2 + x⁴/24 − x⁶/720 ≤ cos x ≤ 1 − x²/2 + x⁴/24`, `x − x³/6 ≤ sin x ≤ x − x³/6 + x⁵/120`
evaluated at `x = π_lo/2880`, `π_hi/2880` with `π_lo = 3.14159265358979323846`, `π_hi = π_lo + 10⁻²⁰`
(checked in the proofs). -/
def baseA : Iv × Iv :=
  (⟨1237939302765725538608397421, 1237939302765725538611294179⟩,
   ⟨1350382833931234506582540, 1350382833931250439870516⟩)

/-- The same for `π/2949120`. -/
def baseB : Iv × Iv :=
  (⟨1237940039284677874951224395, 1237940039284677874951224396⟩,
   ⟨1318733497790145926655, 1318733497790145926660⟩)

def rotStep (b : Iv × Iv) (cs : Iv × Iv) : Iv × Iv :=
  (ivSub (ivMul HP cs.1 b.1) (ivMul HP cs.2 b.2), ivAdd (ivMul HP cs.2 b.1) (ivMul HP cs.1 b.2))

/-- `(cos, sin)` of `n` times the base angle. -/
def rotIter (b : Iv × Iv) : Nat → Iv × Iv
  | 0 => (⟨HP, HP⟩, ⟨0, 0⟩)
  | n + 1 => rotStep b (rotIter b n)


def tabA : Array (Iv × Iv) := Array.ofFn (n := 1441) fun i => rotIter baseA i.1
def tabB : Array (Iv × Iv) := Array.ofFn (n := 1024) fun i => rotIter baseB i.1

/-- Interval for `2³⁰ cos(2π·256k/G)`, `k = 1024 i + j`. -/
def cosEnt (k : Nat) : Iv :=
  let a := tabA[k / 1024]!
  let b := tabB[k % 1024]!
  let v := ivSub (ivMul 1 a.1 b.1) (ivMul 1 a.2 b.2)
  ⟨v.lo / 2 ^ 150, cdiv v.hi (2 ^ 150)⟩

def cosTab : Array Iv := Array.ofFn (n := 1474561) fun k => cosEnt k.1

end FourteenCover.C
