import AtlasN6DyadicEvalJoin
import AtlasN6MonomialBound

namespace Q484.N6

theorem dyadic_monomial : ∀ (ι J X : Type) (S : Finset ι) (T : Finset J)
    (a : ι → ℂ) (z : X → J → ℂ) (e : ι → J → ℕ) (b D : ℕ) (A : ℝ),
    1 ≤ A → (∀ x j, j ∈ T → ‖z x j‖ ≤ A) →
    (∀ i ∈ S, ∑ j ∈ T, e i j ≤ D) →
    ∃ p q : ι → ℤ, Real.log ((2 : ℝ)^b) = (b : ℝ) * Real.log 2 ∧
      (∀ i, p i = ⌊(a i).re * (2 : ℝ)^b⌋ ∧ q i = ⌊(a i).im * (2 : ℝ)^b⌋ ∧
        ‖a i - Complex.mk ((p i : ℝ) / 2^b) ((q i : ℝ) / 2^b)‖ ≤ 2 / (2 : ℝ)^b) ∧
      ∀ x, ‖(∑ i ∈ S, a i * (∏ j ∈ T, z x j ^ e i j)) -
        ∑ i ∈ S, Complex.mk ((p i : ℝ) / 2^b) ((q i : ℝ) / 2^b) *
          (∏ j ∈ T, z x j ^ e i j)‖ ≤
        (S.card : ℝ) * (2 / (2 : ℝ)^b) * A^D := by
  intro ι J X S T a z e b D A hA hz he
  exact dyadic_eval_join ι X S a (fun x i => ∏ j ∈ T, z x j ^ e i j) b D A hA
    (Q484.AtlasN6MonomialBound.uniform ι J X S T z e D A hA hz he)

end Q484.N6
