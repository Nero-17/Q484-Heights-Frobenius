import Q484.Compression.CouplingError

namespace Q484.Unnumbered20
open Q484.Smooth Q484.Compression

theorem earlyN5CommonNorm25 {σ A Register Shift Correction : Type}
    [Fintype σ] [DecidableEq σ] [NormedRing A] [NormedAlgebra ℂ A]
    (K : ℕ) (c : Bool → ℂ) (r q : Bool → σ → ℂ) (B R E M : ℝ)
    (hc : ∀ b, ‖Complex.exp (c b)‖ ≤ B) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hE : 0 ≤ E) (hM : 1 ≤ M)
    (hr : ∀ b i, ‖r b i‖ ≤ R) (hq : ∀ b i, ‖q b i‖ ≤ R)
    (he : ∀ b i, ‖q b i - r b i‖ ≤ E)
    (terms : Finset (σ →₀ ℕ)) (op : (σ →₀ ℕ) → A)
    (shift : Register × Shift → A) (correction : Correction → A)
    (hs : ∀ x, ‖shift x‖ ≤ M) (ht : ∀ x, ‖correction x‖ ≤ M) :
    let coupling := fun (v : Bool → σ → ℂ) (b : Bool) =>
      ∑ d ∈ terms, (phaseCoupling K (fun j => Complex.exp (c b) * expWeight j)
        (phaseLinear (v b))).coeff d • op d
    let letter := fun v => Sum.elim (coupling v) (Sum.elim shift correction)
    let error := B * K * (max 1 ((Fintype.card σ : ℝ) * R))^K * E *
      (∑ d ∈ terms, ‖op d‖)
    (∀ b, ‖coupling r b‖ ≤ M) →
      1 ≤ M + error ∧ 0 ≤ error ∧
      (∀ x, ‖letter r x‖ ≤ M + error) ∧ (∀ x, ‖letter q x‖ ≤ M + error) ∧
      (∀ x, ‖letter q x - letter r x‖ ≤ error) := by
  intro coupling letter error ho
  have hn : 0 ≤ error := by unfold error; positivity
  have ha : ∀ x, ‖letter r x‖ ≤ M := by
    rintro (b | (s | t))
    · exact ho b
    · exact hs s
    · exact ht t
  have hd : ∀ x, ‖letter q x - letter r x‖ ≤ error := by
    rintro (b | (s | t))
    · change ‖coupling q b - coupling r b‖ ≤ error
      unfold coupling error
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro d _
      rw [← sub_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right
        (coupling_error K (c b) (r b) (q b) B R E (hc b) hB hR hE
          (hr b) (hq b) (he b) d) (norm_nonneg _)
    · simpa [letter] using hn
    · simpa [letter] using hn
  refine ⟨hM.trans (le_add_of_nonneg_right hn), hn,
    fun x => (ha x).trans (le_add_of_nonneg_right hn), ?_, hd⟩
  intro x
  calc
    ‖letter q x‖ = ‖letter r x + (letter q x - letter r x)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (ha x) (hd x))

end Q484.Unnumbered20
