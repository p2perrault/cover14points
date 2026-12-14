import FCComp.Check
import FCComp.FOData

/-!
# The branch and bound over slices of the largest side (evaluated)

The largest side index `c ∈ [0, NB)` is cut into the slices `[2000 i, 2000 i + 1999]`, `i < 28`;
the slices are checked by two parallel tasks (the slices of the lists `bbSl1`, `bbSl2`).
-/

namespace FourteenCover.CK

/-- The slice `i`. -/
def bbSlice (i : Nat) : Nat × Nat := (2000 * i, 2000 * i + 1999)

/-- All slices. -/
def bbSlices : List (Nat × Nat) := (List.range 28).map bbSlice

/-- The slices of the first task. -/
def bbSl1 : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27]

/-- The slices of the second task. -/
def bbSl2 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]

/-- The checks of a list of slices. -/
def bbList (av : Array Int) (l : List Nat) : Bool := l.all fun i => bbCheck av (bbSlice i).1 (bbSlice i).2

/-- All slices, in two parallel tasks. -/
def bbAll (av : Array Int) : Bool :=
  let t1 := Task.spawn fun _ => bbList av bbSl1
  let t2 := Task.spawn fun _ => bbList av bbSl2
  t1.get && t2.get

end FourteenCover.CK
