import FCComp.Check

/-!
# Checks on the levels of the overlap engine (evaluated)

The disk radii `[tloL, thiL]` of the levels of `sideK` are computed with verified square roots of
Float proposals; their ranges are checked here for all bins and the level counts of the engines.
-/

namespace FourteenCover.CA

/-- Lower disk radius of the level `j`. -/
def tloL (P nlev j : Int) : Int := if j = 0 then SC else isqrtLoZ (t2lo P j nlev)

/-- Upper disk radius of the level `j`. -/
def thiL (P nlev j : Int) : Int := if j = 0 then SC else isqrtHiZ (t2hi P j nlev)

/-- The levels `j < nlev` have `0 < tloL` and `thiL ≤ 2³¹`. -/
def levOK (P nlev : Int) : Bool :=
  (List.range nlev.toNat).all fun j => decide (0 < tloL P nlev j) && decide (thiL P nlev j ≤ 2 ^ 31)

/-- All bins, all level counts of the engines. -/
def levelsCheck : Bool :=
  (List.range 120).all fun b => [12, 20, 40].all fun n => levOK (price b) n

end FourteenCover.CA
