import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[10000, 11999]` of the largest side (evaluated). -/
theorem bbSlice_05 : bbCheck avData 10000 11999 = true := by native_decide

end FourteenCover.CK
