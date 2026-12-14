import FCComp.FOData

/-!
# The check of the first-order values

`foCheck av = true` iff `aM k + aK k ≤ av[k]` for all `k < 56000`, where `aK` is the arc engine
for `k < 600` and the table sweep for `k ≥ 600` (the table, the polar table and the dilations are
built inside; two tasks).
-/

namespace FourteenCover.CK
open FourteenCover.C64

/-- The geometry of the table (the values of `mkGeom 13 24`). -/
def g13 : TGeom := ⟨13, 16384, 24, 9517, 9541, 16432⟩

/-- `aK` of the base interval `k`: arc engine below `600`, sweep (dilation `3` below `8000`, `7`
above). -/
def aKof (D1 D2 PT RM : ByteArray) (k : Nat) : Int :=
  if k < 600 then aKarc k
  else if k < 8000 then aKsweep g13 D1 PT RM 3 k
  else aKsweep g13 D2 PT RM 7 k

/-- The check of `[k0, k0 + n)`. -/
def foRange (av : Array Int) (D1 D2 PT RM : ByteArray) (k0 n : Nat) : Bool :=
  (List.range n).all fun t => decide (aM (k0 + t) + aKof D1 D2 PT RM (k0 + t) ≤ av[k0 + t]!)

/-- **The first-order check.** -/
def foCheck (av : Array Int) : Bool :=
  let T := buildTable g13 2
  let PT := buildPolar 2
  let RM := ringMax PT
  let D1 := dilate g13 T 3
  let D2 := dilate g13 D1 4
  let t1 := Task.spawn fun _ => foRange av D1 D2 PT RM 0 35000
  let t2 := Task.spawn fun _ => foRange av D1 D2 PT RM 35000 21000
  av.size == 56000 && t1.get && t2.get

end FourteenCover.CK
