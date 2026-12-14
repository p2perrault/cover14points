import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[2000, 3999]` of the largest side (evaluated). -/
theorem bbSlice_01 : bbCheck avData 2000 3999 = true := by native_decide

end FourteenCover.CK
