import Q484.Corners.BoxExact
import Q484.Smooth.LetterWitness

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 8192

theorem earlyN5EncodedShift136 {P W I T Y X Ξ K B : Type} [DecidableEq P] [DecidableEq T]
    [DecidableEq Y] [Fintype T] [Fintype Y] [Fintype W] [Fintype I] [Fintype X]
    [Field K] {k k₁ m : ℕ} (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (encode : B → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (mat : Ξ → Matrix (W × I) (W × I) ℂ)
    (V : Matrix X (T × Y × W × I) ℂ) (A : Matrix (T × Y × W × I) X ℂ)
    (installed : Ξ → Matrix X X ℂ) (admissible : Ξ → Prop) (R : ℕ) (tol : ℝ)
    (henc : ∀ t l, boundedLetter m l → admissible (encode t l))
    (left : ∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      ∃ L E₀ : Matrix X X ℂ, (Z l).map τ - V * registerShift T
        (registerShift Y (mat l)) * A = L + E₀ ∧
      2 * R^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ tol)
    (hs : ∀ l, Sum.map (fun _ => boxRegister P (mat l)) id (letter l) =
      Sum.inl (boxRegister P (mat l)) →
      installed l = V * registerShift T (registerShift Y (mat l)) * A) :
    ∀ t l, boundedLetter m l → ∀ f, letter (encode t l) = Sum.inl f →
      ∃ E₀ : Matrix X X ℂ,
        2 * R^3 * ((Z (encode t l)).map τ - E₀ - installed (encode t l)).rank ≤ Fintype.card X ∧
        ∀ i j, ‖E₀ i j‖ ≤ tol := by
  intro t l hl f hf
  obtain ⟨L, E₀, he, hr, ht⟩ := left _ (henc t l hl) f hf
  refine ⟨E₀, ?_, ht⟩
  rw [hs (encode t l) (by rw [hf] <;> rfl), sub_right_comm, he, add_sub_cancel_right]
  exact hr

end Q484.Corners
