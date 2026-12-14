import FCComp.OvlData
import FCComp.Sym

/-!
# Evaluated checks for the overlap bounds
-/

namespace FourteenCover.CA

/-- The ranges of the disk radii of the levels (checked by evaluation). -/
theorem levelsCheck_ok : levelsCheck = true := by native_decide

end FourteenCover.CA
