import Mathlib

namespace Q484.Compression

theorem n5PathMaxBudget : ∀ {A E J X : Type} [NormedRing A] [NormOneClass A] [Fintype E] [Fintype J]
    (path : J → List X) (original changed : X → A)
    (s K : ℕ) (R M L δ : ℝ)
    (hR : 0 ≤ R) (hM : 1 ≤ M) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (count : (Fintype.card J : ℝ) ≤ (3 * R + 1)^s)
    (length : ∀ j, (path j).length ≤ s * max 1 K)
    (ho : ∀ x, ‖original x‖ ≤ M) (hc : ∀ x, ‖changed x‖ ≤ M)
    (hd : ∀ x, ‖original x - changed x‖ ≤ δ)
    (coefficient : E → J → ℝ)
    (hcoeff : ∀ e j, 0 ≤ coefficient e j ∧ coefficient e j ≤ L)
    (bound err : ℝ)
    (attained : bound = 0 ∨ ∃ e, (∑ j, coefficient e j *
      ‖((path j).map original).prod - ((path j).map changed).prod‖) = bound)
    (readout : err ≤ Real.sqrt (Fintype.card E : ℝ) * bound),
    err ≤ Real.sqrt (Fintype.card E : ℝ) * ((3 * R + 1)^s *
      (((s * max 1 K : ℕ) : ℝ) * (L * M ^ (s * max 1 K)) * δ)) := by
  intro A E J X instA instOne instE instJ path original changed s K R M L δ hR hM hL hδ
    count length ho hc hd coefficient hcoeff bound err attained readout
  have hm : 0 ≤ M := le_trans zero_le_one hM
  have products : ∀ l : List X,
      ‖(l.map original).prod‖ ≤ M ^ l.length ∧
      ‖(l.map original).prod - (l.map changed).prod‖ ≤
        (l.length : ℝ) * M ^ l.length * δ := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor
      · exact (norm_mul_le _ _).trans ((mul_le_mul (ho a) ih.1 (norm_nonneg _) hm).trans_eq
          (pow_succ' M l.length).symm)
      · rw [show original a * (l.map original).prod - changed a * (l.map changed).prod =
            (original a - changed a) * (l.map original).prod +
              changed a * ((l.map original).prod - (l.map changed).prod) by
              rw [sub_mul, mul_sub]; abel]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul (hd a) ih.1 (norm_nonneg _) hδ))
          ((norm_mul_le _ _).trans (mul_le_mul (hc a) ih.2 (norm_nonneg _) hm))).trans ?_
        calc
          _ ≤ δ * M ^ (l.length + 1) + M * ((l.length : ℝ) * M ^ l.length * δ) :=
            add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (Nat.le_succ _)) hδ) le_rfl
          _ = _ := by rw [pow_succ]; ring
  have upper : bound ≤ (3 * R + 1)^s *
      (((s * max 1 K : ℕ) : ℝ) * (L * M ^ (s * max 1 K)) * δ) := by
    rcases attained with h | ⟨e, h⟩
    · rw [h]
      positivity
    · rw [← h]
      calc
        _ ≤ ∑ _j : J, (((s * max 1 K : ℕ) : ℝ) * (L * M ^ (s * max 1 K)) * δ) := by
          apply Finset.sum_le_sum
          intro j _
          have hlen : ((path j).length : ℝ) ≤ ((s * max 1 K : ℕ) : ℝ) := by
            exact_mod_cast length j
          have hp : M ^ (path j).length ≤ M ^ (s * max 1 K) :=
            pow_le_pow_right₀ hM (length j)
          refine (mul_le_mul (hcoeff e j).2 (products (path j)).2 (norm_nonneg _) hL).trans ?_
          calc
            _ ≤ L * (((s * max 1 K : ℕ) : ℝ) * M ^ (s * max 1 K) * δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul hlen hp (pow_nonneg hm _) (Nat.cast_nonneg _)) hδ) hL
            _ = _ := by ring
        _ = (Fintype.card J : ℝ) *
            (((s * max 1 K : ℕ) : ℝ) * (L * M ^ (s * max 1 K)) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right count (by positivity)
  exact readout.trans (mul_le_mul_of_nonneg_left upper (Real.sqrt_nonneg _))

end Q484.Compression
