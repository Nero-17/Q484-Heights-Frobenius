import Q484.Corners.BoxExact

noncomputable section
namespace Q484.Corners
open Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 8192

theorem earlyN5BoxStrong135 {P W I T Y X Ξ K : Type} [DecidableEq P] [DecidableEq T]
    [DecidableEq Y] [Fintype T] [Fintype Y] [Fintype W] [Fintype I] [Fintype X]
    [Field K] {k : ℕ} (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (letter : Ξ → Matrix ((P × W) × I) ((P × W) × I) ℂ ⊕ Finset (Fin k))
    (mat : Ξ → Matrix (W × I) (W × I) ℂ)
    (V : Matrix X (T × Y × W × I) ℂ) (A : Matrix (T × Y × W × I) X ℂ)
    (installed : Ξ → Matrix X X ℂ) (admissible : Ξ → Prop) (R : ℕ)
    (hletter : ∀ l f, letter l = Sum.inl f → f = boxRegister P (mat l))
    (left : ∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      2 * R^3 * ((Z l).map τ - V * registerShift T
        (registerShift Y (mat l)) * A).rank ≤ Fintype.card X)
    (hs : ∀ l, letter l = Sum.inl (boxRegister P (mat l)) →
      installed l = V * registerShift T (registerShift Y (mat l)) * A) :
    ∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      2 * R^3 * ((Z l).map τ - installed l).rank ≤ Fintype.card X := by
  intro l hl f hf
  have h : letter l = Sum.inl (boxRegister P (mat l)) := by
    rw [← hletter l f hf]
    exact hf
  rw [hs l h]
  exact left l hl f hf

end Q484.Corners
