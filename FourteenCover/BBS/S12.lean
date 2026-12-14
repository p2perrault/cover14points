import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[24000, 25999]` of the largest side (evaluated). -/
theorem bbSlice_12 : bbCheck avData 24000 25999 = true := by native_decide

end FourteenCover.CK
