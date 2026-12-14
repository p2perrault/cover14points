import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[20000, 21999]` of the largest side (evaluated). -/
theorem bbSlice_10 : bbCheck avData 20000 21999 = true := by native_decide

end FourteenCover.CK
