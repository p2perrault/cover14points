import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[28000, 29999]` of the largest side (evaluated). -/
theorem bbSlice_14 : bbCheck avData 28000 29999 = true := by native_decide

end FourteenCover.CK
