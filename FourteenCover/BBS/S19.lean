import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[38000, 39999]` of the largest side (evaluated). -/
theorem bbSlice_19 : bbCheck avData 38000 39999 = true := by native_decide

end FourteenCover.CK
