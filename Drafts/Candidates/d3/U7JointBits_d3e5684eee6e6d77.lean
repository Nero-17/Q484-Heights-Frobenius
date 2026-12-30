import Q484.Local.CoefficientHeight
import Q484.Local.GroupRankNormalized
import Q484.Local.GroupRankNorm

namespace Q484.Local
open NumberField
open scoped NumberField

theorem u7JointBits {F : Type} [Field F] [NumberField F] (P : F → Prop) (H : ℝ) :
    jointEnvelope P H → groupRankHeight P (H / Real.log 2) := by
  rintro ⟨f, a, hf, ha, hfin, hinf, hcost⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp (x : ℝ) : (2 : ℝ) ^ (x / Real.log 2) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp
  refine ⟨fun v => f v / Real.log 2 / groupRankDegree v,
    fun v => a v / Real.log 2,
    fun v => div_nonneg (div_nonneg (hf v) h2.le) (groupRankDegree_pos v).le,
    fun v => div_nonneg (ha v) h2.le, ?_, ?_, ?_⟩
  · intro v x hx
    apply (groupRankNorm_single v _ (groupRankDegree_pos v) x _).mpr
    rw [div_mul_cancel₀ _ (groupRankDegree_pos v).ne', hexp]
    exact hfin v x hx
  · intro v x hx
    rw [hexp]
    exact hinf v x hx
  · intro s
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hcost s) h2.le)
    unfold coefficientCost
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · apply Finset.sum_congr rfl
      intro v _
      have hd := (groupRankDegree_pos v).ne'
      rw [div_eq_mul_inv (groupRankDegree v), mul_right_comm,
        ← mul_div_assoc, mul_comm (groupRankDegree v), mul_div_cancel_right₀ _ hd]
      ring
    · apply Finset.sum_congr rfl
      intro v _
      ring

end Q484.Local
