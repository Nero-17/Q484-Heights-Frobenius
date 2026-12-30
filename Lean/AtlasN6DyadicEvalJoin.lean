import AtlasN6DyadicFamily
import AtlasN6EvalRound

namespace Q484.N6

theorem dyadic_eval_join : ∀ (ι X : Type) (S : Finset ι) (a : ι → ℂ)
    (w : X → ι → ℂ) (b D : ℕ) (A : ℝ), 1 ≤ A →
    (∀ x i, i ∈ S → ‖w x i‖ ≤ A^D) →
    ∃ p q : ι → ℤ, Real.log ((2 : ℝ)^b) = (b : ℝ) * Real.log 2 ∧
      (∀ i, p i = ⌊(a i).re * (2 : ℝ)^b⌋ ∧ q i = ⌊(a i).im * (2 : ℝ)^b⌋ ∧
        ‖a i - Complex.mk ((p i : ℝ) / 2^b) ((q i : ℝ) / 2^b)‖ ≤ 2 / (2 : ℝ)^b) ∧
      ∀ x, ‖(∑ i ∈ S, a i * w x i) -
        ∑ i ∈ S, Complex.mk ((p i : ℝ) / 2^b) ((q i : ℝ) / 2^b) * w x i‖ ≤
        (S.card : ℝ) * (2 / (2 : ℝ)^b) * A^D := by
  intro ι X S a w b D A hA hw
  obtain ⟨p, q, hlog, hpq⟩ := dyadic_family ι a b
  have he (i : ι) :
      ‖a i - Complex.mk ((p i : ℝ) / 2^b) ((q i : ℝ) / 2^b)‖ ≤ 2 / (2 : ℝ)^b := by
    simpa only [div_eq_mul_inv, inv_pow] using (hpq i).2.2
  refine ⟨p, q, hlog, fun i => ⟨(hpq i).1, (hpq i).2.1, he i⟩, ?_⟩
  exact Q484.AtlasN6EvalRound.uniform ι X S a
    (fun i => Complex.mk ((p i : ℝ) / 2^b) ((q i : ℝ) / 2^b)) w b D A hA
    (fun i _ => he i) hw

end Q484.N6
