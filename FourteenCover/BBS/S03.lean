import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[6000, 7999]` of the largest side (evaluated). -/
theorem bbSlice_03 : bbCheck avData 6000 7999 = true := by native_decide

end FourteenCover.CK
