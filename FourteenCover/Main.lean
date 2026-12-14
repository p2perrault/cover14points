import FourteenCover.OvlSpecProof
import FourteenCover.FOValidProof
import FourteenCover.FORun
import FCComp.BBRun
import FourteenCover.BBS.S00
import FourteenCover.BBS.S01
import FourteenCover.BBS.S02
import FourteenCover.BBS.S03
import FourteenCover.BBS.S04
import FourteenCover.BBS.S05
import FourteenCover.BBS.S06
import FourteenCover.BBS.S07
import FourteenCover.BBS.S08
import FourteenCover.BBS.S09
import FourteenCover.BBS.S10
import FourteenCover.BBS.S11
import FourteenCover.BBS.S12
import FourteenCover.BBS.S13
import FourteenCover.BBS.S14
import FourteenCover.BBS.S15
import FourteenCover.BBS.S16
import FourteenCover.BBS.S17
import FourteenCover.BBS.S18
import FourteenCover.BBS.S19
import FourteenCover.BBS.S20
import FourteenCover.BBS.S21
import FourteenCover.BBS.S22
import FourteenCover.BBS.S23
import FourteenCover.BBS.S24
import FourteenCover.BBS.S25
import FourteenCover.BBS.S26
import FourteenCover.BBS.S27
import FourteenCover.Split

/-!
# The main theorem: any 14 points in the plane can be covered by disjoint unit disks

* `foCheck_avData` (evaluated): the first-order values `avData` are valid (`FOValid`);
* `ovlSpecN_holds` (proved): the overlap bounds of the engines are valid;
* `bbSlice_nn` (evaluated): the branch and bound succeeds on the 28 slices of the largest side;
* hence the key inequality (`keyIneq_ofN`), and the covering (`fourteen_points_of_key`).
-/

namespace FourteenCover

open CK CA

lemma bbSlices_ok : ∀ s ∈ bbSlices, bbCheck avData s.1 s.2 = true := by
  intro s hs
  unfold bbSlices at hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  have hi' := List.mem_range.mp hi
  interval_cases i
  · exact bbSlice_00
  · exact bbSlice_01
  · exact bbSlice_02
  · exact bbSlice_03
  · exact bbSlice_04
  · exact bbSlice_05
  · exact bbSlice_06
  · exact bbSlice_07
  · exact bbSlice_08
  · exact bbSlice_09
  · exact bbSlice_10
  · exact bbSlice_11
  · exact bbSlice_12
  · exact bbSlice_13
  · exact bbSlice_14
  · exact bbSlice_15
  · exact bbSlice_16
  · exact bbSlice_17
  · exact bbSlice_18
  · exact bbSlice_19
  · exact bbSlice_20
  · exact bbSlice_21
  · exact bbSlice_22
  · exact bbSlice_23
  · exact bbSlice_24
  · exact bbSlice_25
  · exact bbSlice_26
  · exact bbSlice_27

lemma bbSlices_lt : ∀ s ∈ bbSlices, s.2 < NB := by
  intro s hs
  unfold bbSlices at hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  have := List.mem_range.mp hi
  show 2000 * i + 1999 < 56000
  omega

lemma bbSlices_cover : ∀ k < NB, ∃ s ∈ bbSlices, s.1 ≤ k ∧ k ≤ s.2 := by
  intro k hk
  have hk' : k < 56000 := hk
  refine ⟨bbSlice (k / 2000), List.mem_map.mpr ⟨k / 2000, List.mem_range.mpr (by omega), rfl⟩, ?_, ?_⟩
  · show 2000 * (k / 2000) ≤ k
    omega
  · show k ≤ 2000 * (k / 2000) + 1999
    omega

/-- **The key inequality.** -/
theorem keyIneq_holds : KeyIneq :=
  keyIneq_ofN (foValid_of_check foCheck_avData) ovlSpecN_holds bbSlices bbSlices_lt bbSlices_cover
    bbSlices_ok

/-- **Any 14 points of the plane can be covered by disjoint unit disks**: there are centres at
mutual distances at least `2` (closed unit disks with pairwise disjoint interiors) such that every
point is within distance `1` of a centre. -/
theorem fourteen_points (S : Finset ℂ) (hS : S.card ≤ 14) :
    ∃ C : Finset ℂ, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ ‖a - b‖) ∧ ∀ p ∈ S, ∃ a ∈ C, ‖p - a‖ ≤ 1 :=
  fourteen_points_of_key keyIneq_holds S hS

end FourteenCover
