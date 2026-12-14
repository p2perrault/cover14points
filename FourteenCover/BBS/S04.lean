import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[8000, 9999]` of the largest side (evaluated). -/
theorem bbSlice_04 : bbCheck avData 8000 9999 = true := by native_decide

end FourteenCover.CK
