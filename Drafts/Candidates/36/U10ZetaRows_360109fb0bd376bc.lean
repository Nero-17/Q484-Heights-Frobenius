import Q484.MixedFull.Character
import Q484.MixedFull.CharacterFrequency

open Q484.Mixed Matrix

theorem Q484.OneEquation.u10ZetaRows :
    ∀ {L : Type} [Field L] {N : ℕ} [NeZero N] (k d : ℕ) (β : Type) (τ : L →+* ℂ) (ζ : L), τ ζ = ZMod.stdAddChar (1 : ZMod N) → ζ ^ N = 1 → let G := Multiplicative (Fin d → ZMod N); ∀ χ : Fin k × β → G → G →* Lˣ, (∀ r a y, (χ r a y : L) = ζ ^ (dotProduct (Q484.Mixed.divisionQ r a) y.toAdd).val) → (∀ r s a y, χ r a y = χ s a y) ∧ ∃ χ₀ : G → G →* Lˣ, Function.Injective χ₀ ∧ (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧ (∀ a y, (χ₀ a y : L) = ζ ^ (dotProduct a.toAdd y.toAdd).val) ∧ ∀ r, χ r = χ₀ := by
  intro L _ N _ k d β τ ζ hζ hroot G χ hval
  obtain ⟨χ₀, hinj, hmul, hχ₀⟩ := Q484.Mixed.divisionCharacter d τ ζ hζ hroot
  have rows : ∀ r, χ r = χ₀ := by
    intro r
    funext a
    apply MonoidHom.ext
    intro y
    apply Units.ext
    exact (hval r a y).trans (hχ₀ a y).symm
  refine ⟨?_, χ₀, hinj, hmul, hχ₀, rows⟩
  intro r s a y
  rw [rows r, rows s]
