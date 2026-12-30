import Q484.TraceFull.Final
import JResumeTraceGlobal

namespace Q484.TraceFull
open scoped NumberField Classical

theorem earlyN4Samples25 {F U V L : Type} [Field F] [NumberField F]
    [Fintype U] [Fintype V] [Fintype L]
    (places : Finset (Ideal (𝓞 F))) (t : ℕ)
    (original : Matrix U V F) (sample : Ideal (𝓞 F) → L → Matrix U V F)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ d ^ t ≠ 0 ∧
      (∀ (v : ↥places) i (r : Fin t → U) (s : Fin t → V), ∃ z : 𝓞 F,
        algebraMap (𝓞 F) F (d ^ t) * (∏ k, sample v.val i (r k) (s k)) =
          algebraMap (𝓞 F) F z) ∧
      ∀ (coeff : ∀ v, L → K v) (scale : ℝ),
      ((∀ v : ↥places,
        ‖fun j : (Fin t → U) × (Fin t → V) =>
          (∏ k, embed v (original (j.1 k) (j.2 k))) -
            ∑ i, coeff v i * ∏ k, embed v (sample v.val i (j.1 k) (j.2 k))‖ ≤
          (2 : ℝ) ^ (-scale)) ↔
       (∀ (v : ↥places) (j : (Fin t → U) × (Fin t → V)),
        ‖(∏ k, embed v (original (j.1 k) (j.2 k))) -
          ∑ i, coeff v i * ∏ k, embed v (sample v.val i (j.1 k) (j.2 k))‖ ≤
          (2 : ℝ) ^ (-scale))) := by
  obtain ⟨d, hd, hclear⟩ := allSamplePowers
    (fun a : ↥places × L => sample a.1.val a.2)
  refine ⟨d, hd, (hclear t).1, fun v i r s => (hclear t).2 (v, i) r s, ?_⟩
  intro coeff scale
  have hnonneg : 0 ≤ (2 : ℝ) ^ (-scale) := by positivity
  constructor
  · intro h v
    exact (pi_norm_le_iff_of_nonneg hnonneg).mp (h v)
  · intro h v
    exact (pi_norm_le_iff_of_nonneg hnonneg).mpr (h v)

end Q484.TraceFull
