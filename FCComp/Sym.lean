import FCComp.CertData

/-!
# The conjugation of the test points (checked by evaluation)
-/

namespace FourteenCover

/-- The conjugation in the coordinates `(i, j, W)` of the test points. -/
def conjT (t : Int × Int × Nat) : Int × Int × Nat := (t.1 + t.2.1, -t.2.1, t.2.2)

/-- The conjugated test points are a permutation of the test points. -/
def conjCheck : Bool := decide ((testData.map conjT).Perm testData)

end FourteenCover
