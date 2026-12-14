import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[44000, 45999]` of the largest side (evaluated). -/
theorem bbSlice_22 : bbCheck avData 44000 45999 = true := by native_decide

end FourteenCover.CK
