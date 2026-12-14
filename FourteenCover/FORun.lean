import FCComp.FOCheck

/-!
# The first-order check, evaluated

`foCheck avData = true`, by `native_decide` (the compiled checker: the table, the polar table, the
dilations and the 56000 first-order bounds; several hours on two cores).
-/

namespace FourteenCover.CK

theorem foCheck_avData : foCheck avData = true := by native_decide

end FourteenCover.CK
