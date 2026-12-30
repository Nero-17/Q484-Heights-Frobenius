import Q484.Local.GroupRankNormalized

namespace Q484.Local
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem finite_center_root_iff (v : FinitePlace F) (x y r s : F) :
    groupRankAbs v (x - y) ≤ max (groupRankAbs v r) (groupRankAbs v s) ↔
      v (x - y) ≤ max (v r) (v s) := by
  have hp : 0 < (groupRankDegree v)⁻¹ := inv_pos.mpr (groupRankDegree_pos v)
  unfold groupRankAbs
  rw [le_max_iff, le_max_iff,
    Real.rpow_le_rpow_iff (v.val.nonneg (x - y)) (v.val.nonneg r) hp,
    Real.rpow_le_rpow_iff (v.val.nonneg (x - y)) (v.val.nonneg s) hp]

theorem finite_fw_center_compatibility {ι : Type*} (v : FinitePlace F)
    (centers radii : ι → F) :
    (∀ i j, groupRankAbs v (centers i - centers j) ≤
      max (groupRankAbs v (radii i)) (groupRankAbs v (radii j))) ↔
    (∀ i j, v (centers i - centers j) ≤ max (v (radii i)) (v (radii j))) := by
  exact forall_congr' fun i => forall_congr' fun j =>
    finite_center_root_iff v (centers i) (centers j) (radii i) (radii j)

end Q484.Local
