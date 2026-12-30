import Mathlib

namespace Q484.Tensor

theorem ft15UltraCouplingWords : ∀ {K I J : Type} [NormedField K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x y : I → K) (B P C : ℝ) (s : Finset J) (c : J → K) (w : J → List I),
    1 ≤ B → 0 ≤ C → (∀ i, ‖x i‖ ≤ B) → (∀ i, ‖y i‖ ≤ B) →
    (∀ i, ‖x i - y i‖ ≤ (2 : ℝ) ^ (-30 * P)) →
    (∀ j ∈ s, ‖c j‖ * B ^ (w j).length ≤ C) →
    ‖(∑ j ∈ s, c j * ((w j).map x).prod) - ∑ j ∈ s, c j * ((w j).map y).prod‖ ≤
      C * (2 : ℝ) ^ (-30 * P) := by
  classical
  intro K I J inst ultra x y B P C s c w hB hC hx hy he hc
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hd : 0 ≤ (2 : ℝ) ^ (-30 * P) := by positivity
  have bound (l : List I) : ‖(l.map y).prod‖ ≤ B ^ l.length ∧
      ‖(l.map x).prod - (l.map y).prod‖ ≤ B ^ l.length * (2 : ℝ) ^ (-30 * P) := by
    induction l with
    | nil => simpa using hd
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      constructor
      · rw [norm_mul]
        exact mul_le_mul (hy a) ih.1 (norm_nonneg _) hb
      · rw [show x a * (l.map x).prod - y a * (l.map y).prod =
            x a * ((l.map x).prod - (l.map y).prod) +
            (x a - y a) * (l.map y).prod by ring]
        refine (ultra _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, mul_assoc]
          exact mul_le_mul (hx a) ih.2 (norm_nonneg _) hb
        · rw [norm_mul, mul_comm ‖x a - y a‖]
          exact mul_le_mul (ih.1.trans (le_mul_of_one_le_left (pow_nonneg hb _) hB))
            (he a) (norm_nonneg _) (mul_nonneg hb (pow_nonneg hb _))
  rw [← Finset.sum_sub_distrib]
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg hC hd
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (ultra _ _).trans (max_le ?_ (ih fun i hi => hc i (Finset.mem_insert_of_mem hi)))
    rw [← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_left (bound (w j)).2 (norm_nonneg (c j))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc j (Finset.mem_insert_self _ _)) hd

end Q484.Tensor
