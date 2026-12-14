import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[32000, 33999]` of the largest side (evaluated). -/
theorem bbSlice_16 : bbCheck avData 32000 33999 = true := by native_decide

end FourteenCover.CK
