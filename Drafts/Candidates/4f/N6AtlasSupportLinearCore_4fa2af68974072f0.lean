import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Support
namespace Q484.PositiveSection
open MeasureTheory
theorem n6AtlasSupportLinearCore :
∀ {X V K E : Type} [TopologicalSpace X] [MeasurableSpace X] [AddCommGroup E] [Module ℝ E]
    (μ : Measure X) (U : K → Set X) (ρ : K → X → ℝ)
    (e : K → X → V) (F : K → E →ₗ[ℝ] (V → ℂ))
    (S : E → X → ℂ) (r : K → X → ℂ),
    (∀ x, ∃ k, 0 < ρ k x) → (∀ k, tsupport (ρ k) ⊆ U k) →
    (∀ k u x, x ∈ U k → S u x = r k x * F k u (e k x)) →
    (∀ x, ∃ k, x ∈ U k) ∧ (∀ᵐ x ∂μ, ∃ k, x ∈ U k) ∧
    ∃ T : E →ₗ[ℝ] (X → ℂ), ∀ u, T u = S u := by
  intro X V K E _ _ _ _ μ U ρ e F S r hp inside frame
  have cover (x : X) : ∃ k, x ∈ U k := by
    obtain ⟨k, hk⟩ := hp x
    have hmem : x ∈ Function.support (ρ k) := ne_of_gt hk
    exact ⟨k, inside k (subset_closure hmem)⟩
  refine ⟨cover, Filter.Eventually.of_forall cover, ?_⟩
  let T : E →ₗ[ℝ] (X → ℂ) :=
    { toFun := S
      map_add' := by
        intro u v
        funext x
        obtain ⟨k, hx⟩ := cover x
        change S (u + v) x = S u x + S v x
        rw [frame k _ x hx, frame k u x hx, frame k v x hx, map_add, Pi.add_apply, mul_add]
      map_smul' := by
        intro c u
        funext x
        obtain ⟨k, hx⟩ := cover x
        change S (c • u) x = c • S u x
        rw [frame k _ x hx, frame k u x hx, map_smul, Pi.smul_apply, mul_smul_comm] }
  exact ⟨T, fun _ => rfl⟩
end Q484.PositiveSection
