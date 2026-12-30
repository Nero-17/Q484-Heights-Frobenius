import Q484.SignedFull.GridTransformed
import Q484.Readout.TensorShear

open scoped Classical
set_option maxHeartbeats 2200000 in
theorem Q484.MixedSlots.u10MixedFirstCoordinate :
  ∀ {k d : ℕ} (first : Fin d) (Cσ : Matrix (Fin d) (Fin d) ℂ) (τ : ℂ)
    (e₀ : (Fin k → Fin d) → ℂ) (e : Fin d → ℂ),
    τ ≠ 0 →
    let U := fun _ : Fin k => (τ • Cσ⁻¹).transpose
    let h := Q484.Smooth.globalFullTransform U e₀
    let w := τ • ((Cσ⁻¹).mulVec e)
    let mark := fun _ : Fin k => first
    h = Q484.Readout.tensorAction k (τ • Cσ⁻¹) e₀ ∧
    h mark = τ^k * Q484.Readout.tensorAction k Cσ⁻¹ e₀ mark ∧
    (h mark = τ^k ↔ Q484.Readout.tensorAction k Cσ⁻¹ e₀ mark = 1) ∧
    (h mark ≠ 0 ↔ Q484.Readout.tensorAction k Cσ⁻¹ e₀ mark ≠ 0) ∧
    (e₀ = Q484.Readout.pureCoordinates k e → w first = τ →
      h = Q484.Readout.pureCoordinates k w ∧ h mark = τ^k ∧ h mark ≠ 0) := by
  intro k d first Cσ τ e₀ e hτ U h w mark
  have act : h = Q484.Readout.tensorAction k (τ • Cσ⁻¹) e₀ := rfl
  have read : h mark = τ^k * Q484.Readout.tensorAction k Cσ⁻¹ e₀ mark := by
    change (∑ y : Fin k → Fin d, (∏ i, (τ • Cσ⁻¹) (mark i) (y i)) * e₀ y) =
      τ^k * ∑ y : Fin k → Fin d, (∏ i, Cσ⁻¹ (mark i) (y i)) * e₀ y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_assoc]
  refine ⟨act,read,?_,?_,?_⟩
  · rw [read]
    exact mul_eq_left₀ (pow_ne_zero k hτ)
  · rw [read]
    simp only [ne_eq, mul_eq_zero, pow_ne_zero k hτ, false_or]
  · intro hp hw
    have he : h = Q484.Readout.pureCoordinates k w := by
      rw [act,hp,Q484.Readout.tensorAction_pure,Matrix.smul_mulVec]
    have hm : h mark = τ^k := by
      rw [he]
      simp [Q484.Readout.pureCoordinates,mark,hw]
    exact ⟨he,hm,hm.symm ▸ pow_ne_zero k hτ⟩
