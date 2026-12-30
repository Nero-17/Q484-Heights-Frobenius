import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5Step25 {X A : Type} [NormedRing A] [NormOneClass A]
    (original changed : X → A) (B error : ℝ)
    (hb : 1 ≤ B) (he : 0 ≤ error)
    (ho : ∀ x, ‖original x‖ ≤ B) (hc : ∀ x, ‖changed x‖ ≤ B)
    (hd : ∀ x, ‖changed x - original x‖ ≤ error)
    (path : List X) (budget : ℕ) (hlen : path.length ≤ budget)
    (endpoint : A → ℂ) (weight : ℂ) (L : ℝ) (hl : 0 ≤ L)
    (lip : ∀ x y, ‖weight * (endpoint x - endpoint y)‖ ≤ L * ‖x - y‖) :
    ‖weight * (endpoint (path.map changed).prod - endpoint (path.map original).prod)‖ ≤
      (path.length : ℝ) * (L * B ^ budget) * error := by
  have hB : 0 ≤ B := zero_le_one.trans hb
  have bounds (p : List X) :
      ‖(p.map original).prod‖ ≤ B ^ p.length ∧
      ‖(p.map changed).prod - (p.map original).prod‖ ≤
        (p.length : ℝ) * B ^ p.length * error := by
    induction p with
    | nil => simp
    | cons x p ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor
      · exact (norm_mul_le _ _).trans (by
          rw [pow_succ']
          exact mul_le_mul (ho x) ih.1 (norm_nonneg _) hB)
      · rw [show changed x * (p.map changed).prod - original x * (p.map original).prod =
            changed x * ((p.map changed).prod - (p.map original).prod) +
            (changed x - original x) * (p.map original).prod by noncomm_ring]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul (hc x) ih.2 (norm_nonneg _) hB))
          ((norm_mul_le _ _).trans (mul_le_mul (hd x) ih.1 (norm_nonneg _) he))).trans ?_
        rw [pow_succ]
        nlinarith only [mul_nonneg (mul_nonneg he (pow_nonneg hB p.length)) (sub_nonneg.mpr hb)]
  refine (lip _ _).trans ((mul_le_mul_of_nonneg_left (bounds path).2 hl).trans ?_)
  calc
    _ = (path.length : ℝ) * (L * B ^ path.length) * error := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hlen) hl) (Nat.cast_nonneg _)) he

end Q484.Unnumbered20
