import Mathlib
namespace Q484.Smooth
theorem earlyN5SampleBudget91 (k U m a : ℕ) (R C E h δ : ℝ)
    (ha : a+1 ≤ ⌈(m:ℝ)*R^E⌉₊)
    (hh : (U/2+⌈h⌉₊+1)*k ≤ ⌈(m:ℝ)*R^E⌉₊) :
    let M := 2*⌈(m:ℝ)*R^C⌉₊
    let P := (2*U+2*M+1)*U^3
    let Z := ⌈(m:ℝ)*R^E⌉₊
    let d := k*(3*2^k)
    let T₀ := U+(U/2+Z+1)*d+1
    let bits := P+U+(2*U+2*M+T₀+1)+4
    δ ≤ 1 / (2:ℝ)^(P+T₀+1) →
    let T := U+(U/2+max (a+1) ((U/2+⌈h⌉₊+1)*k)+1)*d+1
    T ≤ T₀ ∧ δ ≤ 1 / (2:ℝ)^(P+T+1) ∧
    P+U+(2*U+2*M+T+1)+4 ≤ bits ∧ (2:ℝ)^T ≤ 2^T₀ := by
  intro M P Z d T₀ bits heps T
  have hz : max (a+1) ((U/2+⌈h⌉₊+1)*k) ≤ Z := max_le ha hh
  have ht : T ≤ T₀ := by
    dsimp only [T, T₀]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right d (Nat.add_le_add_right (Nat.add_le_add_left hz _) _)) _) _
  refine ⟨ht, heps.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))), ?_, pow_le_pow_right₀ (by norm_num) ht⟩
  dsimp only [bits]
  omega
end Q484.Smooth
