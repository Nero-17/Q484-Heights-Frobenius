import Mathlib

namespace Q484.Crystal

theorem n22LongParameter {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a₁ a₂ a₃ a₄ a₆ x y : K)
    (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1) (h₃ : ‖a₃‖ ≤ 1)
    (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1)
    (eqn : y^2 + (a₁*x + a₃)*y = x^3 + (a₂*x^2 + a₄*x + a₆))
    (big : 1 < ‖x‖) :
    0 < ‖-(x/y)‖ ∧ ‖-(x/y)‖ < 1 ∧ ‖x‖ = (‖-(x/y)‖⁻¹)^2 := by
  have hxx : ‖x‖ ≤ ‖x‖^2 := by
    simpa using pow_le_pow_right₀ big.le (show 1 ≤ (2 : ℕ) by decide)
  have small : ‖a₂*x^2 + a₄*x + a₆‖ < ‖x^3‖ := by
    rw [norm_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_right₀ big (show 2 < (3 : ℕ) by decide))
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ?_ (h₆.trans (big.le.trans hxx))
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    exact max_le (mul_le_of_le_one_left (by positivity) h₂)
      ((mul_le_of_le_one_left (norm_nonneg _) h₄).trans hxx)
  have left : ‖a₁*x + a₃‖ ≤ ‖x‖ := by
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le (mul_le_of_le_one_left (norm_nonneg _) h₁) (h₃.trans big.le)
  have he := congrArg (fun v : K => ‖v‖) eqn
  change ‖y^2 + (a₁*x + a₃)*y‖ = ‖x^3 + (a₂*x^2 + a₄*x + a₆)‖ at he
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm small.ne', max_eq_left small.le,
      norm_pow] at he
  have xy : ‖x‖ < ‖y‖ := by
    by_contra! h
    have bound := IsUltrametricDist.norm_add_le_max (y^2) ((a₁*x + a₃)*y)
    rw [he,norm_pow,norm_mul] at bound
    apply (pow_lt_pow_right₀ big (show 2 < (3 : ℕ) by decide)).not_ge
    apply bound.trans
    refine max_le (pow_le_pow_left₀ (norm_nonneg _) h _) ?_
    rw [pow_two]
    exact mul_le_mul left h (norm_nonneg _) (norm_nonneg _)
  have py := (norm_nonneg x).trans_lt xy
  have sy : ‖(a₁*x + a₃)*y‖ < ‖y^2‖ := by
    rw [norm_mul,norm_pow,pow_two]
    exact mul_lt_mul_of_pos_right (left.trans_lt xy) py
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm sy.ne', max_eq_left sy.le,
      norm_pow] at he
  have px := zero_lt_one.trans big
  rw [norm_neg,norm_div]
  refine ⟨div_pos px py, (div_lt_one py).mpr xy, ?_⟩
  rw [inv_div,div_pow,he,eq_div_iff (pow_ne_zero 2 px.ne')]
  ring

theorem n22LongDisk {G K : Type*} [AddCommGroup G] [NormedField K] [IsUltrametricDist K]
    (a₁ a₂ a₃ a₄ a₆ x y c : K) (P : G) (N : ℕ) (tors : N • P = 0)
    (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1) (h₃ : ‖a₃‖ ≤ 1)
    (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1)
    (eqn : y^2 + (a₁*x + a₃)*y = x^3 + (a₂*x^2 + a₄*x + a₆))
    (z : G → K) (hz : z 0 = 0) (chart : 1 < ‖x‖ → z P = -(x/y))
    (ball : G → Prop) (origin : ball 0)
    (step : 1 < ‖x‖ → ‖z P‖ < 1 → ∀ Q, ball Q → ‖z Q‖ ≤ ‖z P‖ →
      ball (P+Q) ∧ ‖z (P+Q) - z P - z Q‖ ≤ ‖z P‖^2) :
    (‖x‖ ≤ 1 ∨ ∃ s : ℝ, 0 < s ∧ ‖(N : K)‖ * s ≤ s^2 ∧ ‖x‖ = (s⁻¹)^2) ∧
    ‖x+c‖ ≤ max ‖x‖ ‖c‖ := by
  refine ⟨?_, IsUltrametricDist.norm_add_le_max _ _⟩
  rcases le_or_gt ‖x‖ 1 with h | h
  · exact Or.inl h
  have hp := n22LongParameter a₁ a₂ a₃ a₄ a₆ x y h₁ h₂ h₃ h₄ h₆ eqn h
  rw [← chart h] at hp
  obtain ⟨positive, small, size⟩ := hp
  have it (m : ℕ) : ball (m • P) ∧ ‖z (m • P)‖ ≤ ‖z P‖ ∧
      ‖z (m • P) - (m : K) * z P‖ ≤ ‖z P‖^2 := by
    induction m with
    | zero =>
      rw [zero_smul,hz,Nat.cast_zero,zero_mul,sub_zero,norm_zero]
      exact ⟨origin,positive.le,sq_nonneg _⟩
    | succ m ih =>
      obtain ⟨good,err⟩ := step h small _ ih.1 ih.2.1
      rw [succ_nsmul,add_comm (m • P) P]
      refine ⟨good,?_,?_⟩
      · have sum := (IsUltrametricDist.norm_add_le_max (z P) (z (m • P))).trans
          (max_le le_rfl ih.2.1)
        have bound := (IsUltrametricDist.norm_add_le_max
          (z (P + m • P) - z P - z (m • P)) (z P + z (m • P))).trans
            (max_le (err.trans (pow_le_of_le_one positive.le small.le (by decide))) sum)
        rwa [sub_sub,sub_add_cancel] at bound
      · have bound := (IsUltrametricDist.norm_add_le_max
          (z (P + m • P) - z P - z (m • P)) (z (m • P) - (m : K) * z P)).trans
            (max_le err ih.2.2)
        rw [show z (P + m • P) - (↑(m+1 : ℕ) : K) * z P =
          (z (P + m • P) - z P - z (m • P)) + (z (m • P) - (m : K) * z P) by
            rw [Nat.cast_add,Nat.cast_one]; ring]
        exact bound
  have bound := (it N).2.2
  rw [tors,hz,zero_sub,norm_neg,norm_mul] at bound
  exact Or.inr ⟨‖z P‖,positive,bound,size⟩

end Q484.Crystal
