import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[42000, 43999]` of the largest side (evaluated). -/
theorem bbSlice_21 : bbCheck avData 42000 43999 = true := by native_decide

end FourteenCover.CK
