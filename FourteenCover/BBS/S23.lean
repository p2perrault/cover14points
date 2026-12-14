import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[46000, 47999]` of the largest side (evaluated). -/
theorem bbSlice_23 : bbCheck avData 46000 47999 = true := by native_decide

end FourteenCover.CK
