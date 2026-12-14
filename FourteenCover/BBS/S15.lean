import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[30000, 31999]` of the largest side (evaluated). -/
theorem bbSlice_15 : bbCheck avData 30000 31999 = true := by native_decide

end FourteenCover.CK
