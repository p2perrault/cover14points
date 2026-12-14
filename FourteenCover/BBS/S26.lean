import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[52000, 53999]` of the largest side (evaluated). -/
theorem bbSlice_26 : bbCheck avData 52000 53999 = true := by native_decide

end FourteenCover.CK
