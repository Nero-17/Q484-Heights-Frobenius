import Mathlib.MeasureTheory.Function.L2Space
namespace Q484.PositiveSection
open MeasureTheory
theorem n6AtlasLocalPhaseMeasurable :
∀ {X V K E : Type} [MeasurableSpace X] [MeasurableSpace V] [Countable K]
    (μ : Measure X) (ν : Measure V) (U : K → Set X) (Ω : K → Set V)
    (e : K → X → V) (p : K → V → X) (F : K → E → V → ℂ)
    (S : E → X → ℂ) (r : K → X → ℂ) (a : K → V → ℝ) (M : ℕ),
    (∀ x, ∃ k, x ∈ U k) → (∀ k, MeasurableSet (U k)) →
    (∀ k, Measurable (e k)) → (∀ k, (μ.restrict (U k)).map (e k) = ν.restrict (Ω k)) →
    (∀ k x, x ∈ U k → p k (e k x) = x) →
    (∀ k u x, x ∈ U k → S u x = r k x * F k u (e k x)) →
    (∀ k x, x ∈ U k → ‖r k x‖ = a k (e k x) ^ M) →
    (∀ k, Measurable (a k)) → (∀ k u, Measurable (F k u)) →
    (∀ u, AEStronglyMeasurable (fun x => ‖S u x‖) μ) ∧
    ((∀ k, AEMeasurable (fun y => r k (p k y)) (ν.restrict (Ω k))) →
      ∀ u, AEStronglyMeasurable (S u) μ) := by
  intro X V K E _ _ _ μ ν U Ω e p F S r a M cover hU he push left frame hr ha hF
  have hu : (⋃ k, U k) = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (cover x)
  constructor
  · intro u
    have hm : AEMeasurable (fun x => ‖S u x‖) (μ.restrict (⋃ k, U k)) := by
      refine aemeasurable_iUnion_iff.mpr fun k => ?_
      have h : Measurable (fun x => a k (e k x) ^ M * ‖F k u (e k x)‖) :=
        ((ha k).comp (he k) |>.pow_const M).mul ((hF k u).comp (he k)).norm
      refine h.aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem (hU k)] with x hx
      rw [frame k u x hx, norm_mul, hr k x hx]
    rw [hu, Measure.restrict_univ] at hm
    exact hm.aestronglyMeasurable
  · intro phase u
    have hm : AEMeasurable (S u) (μ.restrict (⋃ k, U k)) := by
      refine aemeasurable_iUnion_iff.mpr fun k => ?_
      have h := phase k
      rw [← push k] at h
      have hloc := h.comp_aemeasurable' (he k).aemeasurable
      refine (hloc.mul ((hF k u).comp (he k)).aemeasurable).congr ?_
      filter_upwards [ae_restrict_mem (hU k)] with x hx
      change r k (p k (e k x)) * F k u (e k x) = S u x
      rw [left k x hx, frame k u x hx]
    rw [hu, Measure.restrict_univ] at hm
    exact hm.aestronglyMeasurable
end Q484.PositiveSection
