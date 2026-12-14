import FCComp.BBRun

/-!
# The branch and bound, evaluated

`bbAll avData = true`, by `native_decide` (the checked branch and bound over all slices of the
largest side, in two parallel tasks).
-/

namespace FourteenCover.CK

theorem bbAll_avData : bbAll avData = true := by native_decide

end FourteenCover.CK
