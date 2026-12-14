import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[18000, 19999]` of the largest side (evaluated). -/
theorem bbSlice_09 : bbCheck avData 18000 19999 = true := by native_decide

end FourteenCover.CK
