import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[36000, 37999]` of the largest side (evaluated). -/
theorem bbSlice_18 : bbCheck avData 36000 37999 = true := by native_decide

end FourteenCover.CK
