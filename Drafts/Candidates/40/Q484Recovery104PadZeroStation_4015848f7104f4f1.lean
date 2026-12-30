import Q484Recovery104PadDenominator
import Q484Recovery104ZeroWidth

namespace Q484.Tensor
open Q484.Smooth
open scoped NumberField

theorem recovery104PadZeroStation {X K : Type} [Fintype X] [DecidableEq X]
    [Field K] [NumberField K] {s : ℕ}
    (correction : (Fin s × Bool) → Matrix X X ℂ)
    (v : (Fin s × Bool) → ℕ → K)
    (A : ∀ i, Matrix X (Fin (correction i).rank) K)
    (B : ∀ i, Matrix (Fin (correction i).rank) X K)
    (n precision : ℕ) :
    let D := Ideal.span {(↑((2 : ℕ)^precision) : 𝓞 K)}
    (∀ i a, a ∈ Finset.range (2*n+1) → IdealClears D (v i a)) →
    (∀ i x j, IdealClears D (A i x j)) →
    (∀ i j x, IdealClears D (B i j x)) →
    ∀ i ρ (h : (correction i).rank ≤ ρ),
      ∃ (left : Matrix X (Fin ρ) K) (right : Matrix (Fin ρ) X K),
        (∀ a ∈ Finset.range (2*n+1), IdealClears D (v i a)) ∧
        (∀ x j, IdealClears D (left x j)) ∧
        (∀ j x, IdealClears D (right j x)) ∧
        ∀ τ : K →+* ℂ,
          left.map τ = embedCols (Fin.castLEEmb h) ((A i).map τ) ∧
          right.map τ = embedRows (Fin.castLEEmb h) ((B i).map τ) ∧
          left.map τ * right.map τ = (A i * B i).map τ ∧
          ((correction i).rank = 0 →
            A i * B i = 0 ∧ left.map τ * right.map τ = 0 ∧
            ∀ words : ℕ → Matrix X X ℂ,
              left.map τ * right.map τ +
                ∑ a ∈ Finset.range (2*n+1), τ (v i a) • words a =
                ∑ a ∈ Finset.range (2*n+1), τ (v i a) • words a) := by
  intro D hv ha hb i ρ h
  let e := Fin.castLEEmb h
  let left : Matrix X (Fin ρ) K := Matrix.of fun x j =>
    ∑ t, if j = e t then A i x t else 0
  let right : Matrix (Fin ρ) X K := Matrix.of fun j x =>
    ∑ t, if j = e t then B i t x else 0
  obtain ⟨hv', ha', hb', hmap⟩ :=
    recovery104PadDenominator correction v A B n precision hv ha hb i ρ h
  refine ⟨left, right, hv', ha', hb', ?_⟩
  intro τ
  have hl : left.map τ = embedCols e ((A i).map τ) := (hmap τ).1
  have hr : right.map τ = embedRows e ((B i).map τ) := (hmap τ).2
  have hp : left.map τ * right.map τ = (A i * B i).map τ := by
    rw [hl, hr, embed_mul]
    ext x y
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  refine ⟨hl, hr, hp, ?_⟩
  intro hz
  obtain ⟨hab, hm, _, hw⟩ := recovery104ZeroWidth correction v A B i hz ρ τ
  refine ⟨hab, hp.trans hm, ?_⟩
  intro words
  rw [hp]
  exact hw (Finset.range (2*n+1)) words

end Q484.Tensor
