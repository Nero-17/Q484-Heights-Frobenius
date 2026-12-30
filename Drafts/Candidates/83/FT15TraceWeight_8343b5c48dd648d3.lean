import Q484.Tensor.SliceTraceOutput

namespace Q484.Tensor

theorem ft15TraceWeight :
    ∀ {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
      (w : I → ℂ) (x y : I → E) (δ : I → ℝ),
      (∀ i, ‖x i - y i‖ ≤ δ i) →
      ‖(∑ i, w i • x i) - ∑ i, w i • y i‖ ≤ ∑ i, ‖w i‖ * δ i := by
  intro I E fi ng ns w x y δ h
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem ft15TraceSample :
    ∀ {F J : Type} [Field F] [NumberField F] [Fintype J]
      (a : F) (T : J → F) (y : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J)
      (δ : (F →ₐ[ℚ] ℂ) → ℝ) (model : EuclideanSpace ℂ J) (err : ℝ),
      (∀ σ : F →ₐ[ℚ] ℂ,
        ‖(WithLp.toLp 2 (fun j => σ (T j)) : EuclideanSpace ℂ J) - y σ‖ ≤ δ σ) →
      model = ∑ σ : F →ₐ[ℚ] ℂ, σ a • y σ →
      (∑ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ * δ σ) ≤ err →
      ‖Q484.Criterion.rawVector a T - model‖ ≤ err := by
  intro F J hf nf fj a T y δ model err h hm hb
  let x : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J :=
    fun σ => WithLp.toLp 2 (fun j => σ (T j))
  have hr : Q484.Criterion.rawVector a T = ∑ σ : F →ₐ[ℚ] ℂ, σ a • x σ := by
    ext j
    have evalSum (s : Finset (F →ₐ[ℚ] ℂ))
        (f : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J) :
        (∑ σ ∈ s, f σ) j = ∑ σ ∈ s, f σ j := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]
    rw [evalSum]
    simp [Q484.Criterion.rawVector, x]
  rw [hr, hm]
  exact (ft15TraceWeight (fun σ : F →ₐ[ℚ] ℂ => σ a) x y δ h).trans hb

end Q484.Tensor
