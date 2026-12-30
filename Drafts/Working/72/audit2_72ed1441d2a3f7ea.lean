import Mathlib

namespace Q484.Readout
open MvPolynomial

theorem ft15JetNumeratorBudget {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (H : ℤ) (a : ι → ℤ) (f : MvPolynomial ι ℤ)
    (hH : 2 ≤ H) (ha : ∀ i, |a i| ≤ (r : ℤ))
    (hf : ∀ m, |f.coeff m| ≤ H)
    (hg : |eval a f| ≤ (Nat.choose (Fintype.card ι + r) r : ℤ) * H * (r : ℤ)^r)
    (w : Fin (Fintype.card ι * r) → Unit ⊕ (ι ⊕ (ι × ι))) :
    let b : Unit ⊕ (ι ⊕ (ι × ι)) → MvPolynomial ι ℤ :=
      Sum.elim (fun _ => 1) (Sum.elim (fun i => X i - C (a i))
        (fun ij => C ((1 : Matrix ι ι ℤ) ij.1 ij.2)))
    ∀ m, |(C (eval a f) * (∏ i, C (eval a (b (w i)))) -
      f * ∏ i, b (w i)).coeff m| ≤
      (Nat.choose (Fintype.card ι + r) r : ℤ) * H *
        ((r : ℤ)^r + (1 + (r : ℤ))^(Fintype.card ι * r)) := by
  intro b m
  have hh : 0 ≤ H := by omega
  have one : 1 ≤ 1 + (r : ℤ) := by omega
  have small (j) : |eval a (b j)| ≤ 1 := by
    rcases j with (_ | (i | ij))
    · simp [b]
    · simp [b]
    · by_cases h : ij.1 = ij.2 <;> simp [b, Matrix.one_apply, h]
  have step (p : MvPolynomial ι ℤ) (M : ℤ) (hM : 0 ≤ M)
      (hp : ∀ d, |p.coeff d| ≤ M) (j) (d) :
      |(b j * p).coeff d| ≤ (1 + (r : ℤ)) * M := by
    have hm := le_mul_of_one_le_left hM one
    rcases j with (_ | (i | ij))
    · simpa [b] using (hp d).trans hm
    · change |((X i - C (a i)) * p).coeff d| ≤ _
      rw [sub_mul, coeff_sub, coeff_C_mul, add_mul, one_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [coeff_X_mul']
        split
        · exact hp _
        · simpa using hM
      · rw [abs_mul]
        exact mul_le_mul (ha i) (hp d) (abs_nonneg _) (by positivity)
    · by_cases h : ij.1 = ij.2
      · simpa [b, Matrix.one_apply, h] using (hp d).trans hm
      · simpa [b, Matrix.one_apply, h] using hM.trans hm
  have prod (s : Finset (Fin (Fintype.card ι * r))) (d) :
      |((∏ i ∈ s, b (w i)) * f).coeff d| ≤ (1 + (r : ℤ))^s.card * H := by
    induction s using Finset.induction_on generalizing d with
    | empty => simpa using hf d
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_assoc,
        pow_succ', mul_assoc]
      exact step _ _ (by positivity) ih _ _
  have cprod (s : Finset (Fin (Fintype.card ι * r))) :
      |∏ i ∈ s, eval a (b (w i))| ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, abs_mul]
      simpa using mul_le_mul (small (w i)) ih (abs_nonneg _) (by norm_num)
  have hc : (1 : ℤ) ≤ Nat.choose (Fintype.card ι + r) r := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left r (Fintype.card ι))
  rw [coeff_sub, mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← map_prod, ← map_mul, coeff_C]
    split
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (cprod Finset.univ)).trans hg
    · rw [abs_zero]
      exact (abs_nonneg _).trans hg
  · rw [mul_comm f]
    have hp := prod Finset.univ m
    rw [Finset.card_univ, Fintype.card_fin, mul_comm _ H] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hh hc) (by positivity))

end Q484.Readout

#print axioms Q484.Readout.ft15JetNumeratorBudget
