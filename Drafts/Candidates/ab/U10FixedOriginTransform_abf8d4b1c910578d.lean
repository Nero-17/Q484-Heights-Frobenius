import Q484.CompareFull.AutoOrigin
import Q484.Smooth.GlobalCosetDirection

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem Q484.MixedSlots.u10FixedOriginTransform :
  ∀ {L K : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field K] [NumberField K] [Algebra L K] {k d : ℕ}
    (e : Fin d → L) (σ₀ : K →ₐ[ℚ] ℂ)
    (Cσ : Matrix (Fin d) (Fin d) ℂ) (τ : ℂ),
    (∀ z, σ₀ (algebraMap L K z) = algebraMap L ℂ z) →
    IsUnit Cσ.det → τ ≠ 0 →
    let U := fun _ : Fin k => (τ • Cσ⁻¹).transpose
    let V := fun _ : Fin k => (τ⁻¹ • Cσ).transpose
    let w := τ • ((Cσ⁻¹).mulVec (fun j => algebraMap L ℂ (e j)))
    (∀ i, V i * U i = 1) ∧
    (∀ i, (U i).transpose.mulVec (fun j => σ₀ (algebraMap L K (e j))) = w) ∧
    Q484.Smooth.globalFullTransform U (fun j => σ₀ (Q484.CompareFull.autoTensor K k e j)) =
      (fun x => ∏ i, w (x i)) := by
  intro L K _ _ _ _ _ _ k d e σ₀ Cσ τ hσ hC hτ U V w
  have act (i : Fin k) : (U i).transpose.mulVec (fun j => σ₀ (algebraMap L K (e j))) = w := by
    unfold U w
    simp only [Matrix.transpose_transpose, Matrix.smul_mulVec, hσ]
  refine ⟨?_, act, ?_⟩
  · intro i
    unfold V U
    rw [← Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ hC, smul_smul, mul_inv_cancel₀ hτ, one_smul,
      Matrix.transpose_one]
  · have hp : (fun j => σ₀ (Q484.CompareFull.autoTensor K k e j)) =
        (fun j : Fin k → Fin d => ∏ i, σ₀ (algebraMap L K (e (j i)))) := by
      funext j
      simp only [Q484.CompareFull.autoTensor, map_prod]
    rw [hp]
    funext x
    rw [Q484.Smooth.globalFullTransform_pure U (fun _ j => σ₀ (algebraMap L K (e j))) x]
    exact Finset.prod_congr rfl fun i _ => congrFun (act i) (x i)
