import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[0, 1999]` of the largest side (evaluated). -/
theorem bbSlice_00 : bbCheck avData 0 1999 = true := by native_decide

end FourteenCover.CK
