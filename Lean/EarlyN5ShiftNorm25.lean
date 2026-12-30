import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5ShiftNorm25 {A Register Shift Correction : Type} [NormedRing A]
    (coupling changed : Bool → A) (shift localized : Register × Shift → A)
    (correction : Correction → A) (M error localization : ℝ)
    (hM : 1 ≤ M) (he : 0 ≤ error) (hl : 0 ≤ localization)
    (hc : ∀ b, ‖coupling b‖ ≤ M) (hs : ∀ x, ‖shift x‖ ≤ M)
    (ht : ∀ x, ‖correction x‖ ≤ M)
    (hd : ∀ b, ‖changed b - coupling b‖ ≤ error)
    (hz : ∀ x, ‖localized x - shift x‖ ≤ localization) :
    let original := Sum.elim coupling (Sum.elim shift correction)
    let perturbed := Sum.elim changed (Sum.elim localized correction)
    1 ≤ M + (error + localization) ∧ 0 ≤ error + localization ∧
    (∀ x, ‖original x‖ ≤ M) ∧
    (∀ x, ‖perturbed x‖ ≤ M + (error + localization)) ∧
    (∀ x, ‖perturbed x - original x‖ ≤ error + localization) ∧
    (error + localization ≤ 1 → ∀ x, ‖perturbed x‖ ≤ M + 1) := by
  intro original perturbed
  have hn := add_nonneg he hl
  have ho : ∀ x, ‖original x‖ ≤ M := by
    rintro (b | (s | t))
    · exact hc b
    · exact hs s
    · exact ht t
  have diff : ∀ x, ‖perturbed x - original x‖ ≤ error + localization := by
    rintro (b | (s | t))
    · exact (hd b).trans (le_add_of_nonneg_right hl)
    · exact (hz s).trans (le_add_of_nonneg_left he)
    · simpa [original, perturbed] using hn
  have hp : ∀ x, ‖perturbed x‖ ≤ M + (error + localization) := by
    intro x
    calc
      ‖perturbed x‖ = ‖original x + (perturbed x - original x)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (ho x) (diff x))
  exact ⟨hM.trans (le_add_of_nonneg_right hn), hn, ho, hp, diff,
    fun h x => (hp x).trans (add_le_add le_rfl h)⟩

end Q484.Unnumbered20
