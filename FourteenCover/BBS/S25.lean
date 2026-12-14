import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[50000, 51999]` of the largest side (evaluated). -/
theorem bbSlice_25 : bbCheck avData 50000 51999 = true := by native_decide

end FourteenCover.CK
