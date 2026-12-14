import FCComp.Check
import FCComp.FOData

namespace FourteenCover.CK

/-- The branch and bound on the slice `[54000, 55999]` of the largest side (evaluated). -/
theorem bbSlice_27 : bbCheck avData 54000 55999 = true := by native_decide

end FourteenCover.CK
