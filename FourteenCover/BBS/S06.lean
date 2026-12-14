import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[12000, 13999]` of the largest side (evaluated). -/
theorem bbSlice_06 : bbCheck avData 12000 13999 = true := by native_decide

end FourteenCover.CK
