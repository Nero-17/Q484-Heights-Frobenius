import Mathlib
namespace Q484.PackSeven
open MeasureTheory

theorem bench18_B23 {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f g : ℕ → X → ℝ) (shift : X → X → X)
    (B : ℝ) (q : ℕ) (h0 : ∀ x, |f 0 x| ≤ 1)
    (hstep : ∀ k < q, ∀ x,
      f (k + 1) x = ∫ y, g k y * f k (shift x y) ∂ν)
    (hg : ∀ k < q, Integrable (fun y => |g k y|) ν)
    (hint : ∀ k < q, ∀ x,
      Integrable (fun y => |g k y| * |f k (shift x y)|) ν)
    (hB : ∀ k < q, (∫ y, |g k y| ∂ν) ≤ B) :
    ∀ k ≤ q, ∀ x, |f k x| ≤ B ^ k := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.PackSeven
