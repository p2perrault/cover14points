import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[14000, 15999]` of the largest side (evaluated). -/
theorem bbSlice_07 : bbCheck avData 14000 15999 = true := by native_decide

end FourteenCover.CK
