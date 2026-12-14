import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[4000, 5999]` of the largest side (evaluated). -/
theorem bbSlice_02 : bbCheck avData 4000 5999 = true := by native_decide

end FourteenCover.CK
