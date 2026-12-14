import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[34000, 35999]` of the largest side (evaluated). -/
theorem bbSlice_17 : bbCheck avData 34000 35999 = true := by native_decide

end FourteenCover.CK
