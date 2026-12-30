import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
namespace Q484.PositiveSection
open MeasureTheory
open scoped InnerProductSpace
theorem n6DenseCoreL2Realization :
∀ {X E U : Type} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ιU : E →ₗᵢ[ℝ] U) (S : E →ₗ[ℝ] (X → ℂ)),
    DenseRange ιU → (∀ u, MemLp (S u) 2 μ) →
    (∀ u, (∫ x, ‖S u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2) →
    ∃ Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ, ∀ u, S u =ᵐ[μ] (Jlp (ιU u) : X → ℂ) := by
  intro X E U _ μ _ _ _ _ ιU S dense mem energy
  let F : E →ₗ[ℝ] Lp ℂ 2 μ :=
    { toFun := fun u => (mem u).toLp (S u)
      map_add' := by
        intro u v
        rw [← MemLp.toLp_add (mem u) (mem v)]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.Eventually.of_forall
          (fun x => congrFun (map_add S u v) x))
      map_smul' := by
        intro c u
        change (mem (c • u)).toLp (S (c • u)) = c • (mem u).toLp (S u)
        rw [← MemLp.toLp_const_smul c (mem u)]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.Eventually.of_forall
          (fun x => congrFun (map_smul S c u) x)) }
  have rep (u : E) : (F u : X → ℂ) =ᵐ[μ] S u := (mem u).coeFn_toLp
  have hn (u : E) : ‖F u‖ = ‖ιU.toLinearMap u‖ := by
    change ‖F u‖ = ‖ιU u‖
    rw [ιU.norm_map]
    have sq : ‖F u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← energy u]
      change (∫ x, ⟪F u x, F u x⟫_ℝ ∂μ) = _
      apply integral_congr_ae
      filter_upwards [rep u] with x hx
      change ⟪F u x, F u x⟫_ℝ = ‖S u x‖ ^ 2
      rw [hx, real_inner_self_eq_norm_sq]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt sq
  have hd : DenseRange ιU.toLinearMap := dense
  refine ⟨F.extendOfIsometry hd hn, ?_⟩
  intro u
  change S u =ᵐ[μ] (F.extendOfIsometry hd hn (ιU.toLinearMap u) : X → ℂ)
  rw [LinearMap.extendOfIsometry_eq]
  exact (rep u).symm
end Q484.PositiveSection
