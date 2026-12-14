import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[40000, 41999]` of the largest side (evaluated). -/
theorem bbSlice_20 : bbCheck avData 40000 41999 = true := by native_decide

end FourteenCover.CK
