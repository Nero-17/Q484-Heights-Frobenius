import Mathlib

namespace Q484.Tensor

private theorem finiteWordError {K I : Type} [NormedField K]
    (x y : I → K) (B δ : ℝ) (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (he : ∀ i, ‖x i - y i‖ ≤ δ) (s : Finset I) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ (s.card : ℝ) * B ^ (s.card - 1) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hp : ‖∏ i ∈ s, y i‖ ≤ B ^ s.card := by
      rw [norm_prod]
      simpa using (Finset.prod_le_prod₀ (s := s) (g := fun _ => B)
        (fun i _ => norm_nonneg (y i)) (fun i _ => hy i))
    rw [show x a * (∏ i ∈ s, x i) - y a * (∏ i ∈ s, y i) =
        x a * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) +
          (x a - y a) * (∏ i ∈ s, y i) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hx a) ih (norm_nonneg _) hB)
      (mul_le_mul (he a) hp (norm_nonneg _) hd)).trans ?_
    cases s.card with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one,
        Nat.cast_succ, pow_succ]
      exact le_of_eq (by ring)

theorem ft15TensorError :
    ∀ {K I : Type} [NormedField K] (x y : I → K) (B P : ℝ),
    0 ≤ B → (∀ i, ‖x i‖ ≤ B) → (∀ i, ‖y i‖ ≤ B) →
    (∀ i, ‖x i - y i‖ ≤ (2 : ℝ) ^ (-30 * P)) →
    ∀ (n : ℕ) (word : Fin n → I),
      ‖(∏ a, x (word a)) - ∏ a, y (word a)‖ ≤
        (n : ℝ) * B ^ (n - 1) * (2 : ℝ) ^ (-30 * P) := by
  intro K I inst x y B P hB hx hy he n word
  simpa using finiteWordError (fun a => x (word a)) (fun a => y (word a))
    B ((2 : ℝ) ^ (-30 * P)) hB (by positivity)
    (fun a => hx (word a)) (fun a => hy (word a)) (fun a => he (word a)) Finset.univ

theorem ft15TensorPolynomialError :
    ∀ {K I J : Type} [NormedField K] (x y : I → K) (B P : ℝ),
    0 ≤ B → (∀ i, ‖x i‖ ≤ B) → (∀ i, ‖y i‖ ≤ B) →
    (∀ i, ‖x i - y i‖ ≤ (2 : ℝ) ^ (-30 * P)) →
    ∀ (s : Finset J) (c : J → K) (n : J → ℕ) (word : ∀ j, Fin (n j) → I),
      ‖(∑ j ∈ s, c j * ∏ a, x (word j a)) - ∑ j ∈ s, c j * ∏ a, y (word j a)‖ ≤
        ∑ j ∈ s, ‖c j‖ * ((n j : ℝ) * B ^ (n j - 1) * (2 : ℝ) ^ (-30 * P)) := by
  intro K I J inst x y B P hB hx hy he s c n word
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (ft15TensorError x y B P hB hx hy he (n j) (word j)) (norm_nonneg _)

end Q484.Tensor
