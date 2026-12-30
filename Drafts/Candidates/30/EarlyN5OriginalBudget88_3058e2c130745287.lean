import Mathlib
namespace Q484.Smooth
set_option maxHeartbeats 3000000
theorem earlyN5OriginalBudget88 (U M P bits k a H R shift : ℕ) (h δ : ℝ)
    (hH : 1 ≤ H) (hu : U ≤ H) (hm : M ≤ H) (ha : a ≤ H)
    (hh : h ≤ (H : ℝ)) (hr : 4 ≤ R)
    (hk : 2 + (3*k+4)*(k*(3*2^k)) ≤ R) (hp : P ≤ H*R)
    (hs : H*R^2 ≤ shift) (hb : H*R^3 ≤ bits)
    (he : δ ≤ 1 / (2 : ℝ)^shift) :
    δ ≤ 1 / (2 : ℝ)^(P+H*R+1) ∧
    U + (U/2 + max (a+1) ((U/2+⌈h⌉₊+1)*k) + 1)*(k*(3*2^k)) + 1 ≤ H*R ∧
    P+U+(2*U+2*M+H*R+1)+4 ≤ bits := by
  have hc : ⌈h⌉₊ ≤ H := Nat.ceil_le.mpr hh
  have h4 : 4*H ≤ H*R := by
    rw [Nat.mul_comm 4 H]
    exact Nat.mul_le_mul_left H hr
  have hsq : 4*(H*R) ≤ H*R^2 := by
    rw [pow_two, ← Nat.mul_assoc H R R, Nat.mul_comm 4 (H*R)]
    exact Nat.mul_le_mul_left (H*R) hr
  have hcube : 4*(H*R^2) ≤ H*R^3 := by
    rw [pow_succ R 2, ← Nat.mul_assoc H (R^2) R, Nat.mul_comm 4 (H*R^2)]
    exact Nat.mul_le_mul_left (H*R^2) hr
  refine ⟨he.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))), ?_, by omega⟩
  have hmul := Nat.mul_le_mul_right k (show U/2+⌈h⌉₊+1 ≤ 3*H by omega)
  have hmax : max (a+1) ((U/2+⌈h⌉₊+1)*k) ≤ 2*H+3*H*k := by omega
  have hcoef : U/2 + max (a+1) ((U/2+⌈h⌉₊+1)*k) + 1 ≤ H*(3*k+4) := by
    calc
      _ ≤ 4*H+3*H*k := by omega
      _ = _ := by ring
  have hd := Nat.mul_le_mul_right (k*(3*2^k)) hcoef
  have hlarge := Nat.mul_le_mul_left H hk
  rw [Nat.mul_add H 2, ← Nat.mul_assoc H (3*k+4)] at hlarge
  omega
end Q484.Smooth
