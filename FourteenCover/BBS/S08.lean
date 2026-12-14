import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[16000, 17999]` of the largest side (evaluated). -/
theorem bbSlice_08 : bbCheck avData 16000 17999 = true := by native_decide

end FourteenCover.CK
