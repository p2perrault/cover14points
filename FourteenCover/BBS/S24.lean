import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[48000, 49999]` of the largest side (evaluated). -/
theorem bbSlice_24 : bbCheck avData 48000 49999 = true := by native_decide

end FourteenCover.CK
