import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[22000, 23999]` of the largest side (evaluated). -/
theorem bbSlice_11 : bbCheck avData 22000 23999 = true := by native_decide

end FourteenCover.CK
