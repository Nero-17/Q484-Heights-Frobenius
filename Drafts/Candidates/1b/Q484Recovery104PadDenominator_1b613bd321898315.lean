import Q484.Tensor.UniformEmbed
import Q484.Tensor.RoundStation

namespace Q484.Tensor
open Q484.Smooth Q484.Compression
open scoped NumberField

theorem recovery104PadDenominator {X K : Type} [Fintype X] [DecidableEq X]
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
      let e := Fin.castLEEmb h
      let left : Matrix X (Fin ρ) K := Matrix.of fun x j =>
        ∑ t, if j = e t then A i x t else 0
      let right : Matrix (Fin ρ) X K := Matrix.of fun j x =>
        ∑ t, if j = e t then B i t x else 0
      (∀ a ∈ Finset.range (2*n+1), IdealClears D (v i a)) ∧
      (∀ x j, IdealClears D (left x j)) ∧
      (∀ j x, IdealClears D (right j x)) ∧
      ∀ τ : K →+* ℂ, left.map τ = embedCols e ((A i).map τ) ∧
        right.map τ = embedRows e ((B i).map τ) := by
  intro D hv ha hb i ρ h e left right
  have hz : IdealClears D (0 : K) := fun a _ => ⟨0, by simp⟩
  refine ⟨hv i, ?_, ?_, ?_⟩
  · intro x j
    simp only [left, Matrix.of_apply]
    apply IdealClears.sum
    intro t _
    split
    · exact ha i x t
    · exact hz
  · intro j x
    simp only [right, Matrix.of_apply]
    apply IdealClears.sum
    intro t _
    split
    · exact hb i t x
    · exact hz
  · intro τ
    constructor
    · ext x j
      simp [left, embedCols, padLeft, Matrix.mul_apply, inclusion, Function.swap,
        map_sum, mul_ite]
    · ext j x
      simp [right, embedRows, padRight, Matrix.mul_apply, inclusion, map_sum, ite_mul]

end Q484.Tensor
