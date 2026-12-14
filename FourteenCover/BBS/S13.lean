import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[26000, 27999]` of the largest side (evaluated). -/
theorem bbSlice_13 : bbCheck avData 26000 27999 = true := by native_decide

end FourteenCover.CK
