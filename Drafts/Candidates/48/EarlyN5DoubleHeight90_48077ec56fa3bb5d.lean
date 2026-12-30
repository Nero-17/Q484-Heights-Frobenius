import Mathlib
namespace Q484.Smooth
theorem earlyN5DoubleHeight90 (m C T L U : ℕ) (R : ℝ)
    (hm : 1 ≤ m) (hr : 4 ≤ R) (ht : C+3 < T) (hl : T ≤ L)
    (hu : U ≤ m) (hc : ((5*U^3 : ℕ) : ℝ) ≤ R) :
    let M := 2*⌈(m:ℝ)*R^C⌉₊
    1 ≤ M ∧ U ≤ M ∧ (2*U+2*M+1)*U^3 ≤ M*⌊R⌋₊ ∧
    M*⌊R⌋₊^2 ≤ ⌊(m:ℝ)*R^T⌋₊ ∧ M*⌊R⌋₊^3 ≤ ⌈(m:ℝ)*R^L⌉₊ := by
  intro M
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 ≤ R := by linarith
  have hmx : (m:ℝ) ≤ (m:ℝ)*R^C :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr1)
  have h1 : (1:ℝ) ≤ (m:ℝ)*R^C := le_trans (by exact_mod_cast hm) hmx
  have hmc : m ≤ ⌈(m:ℝ)*R^C⌉₊ := by exact_mod_cast hmx.trans (Nat.le_ceil _)
  have hmM : m ≤ M := by dsimp [M]; omega
  have hv : (M:ℝ) ≤ (m:ℝ)*R^C * R := by
    dsimp [M]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have h := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*R^C by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hr)]
  have aux (j t : ℕ) (hjt : C+1+j ≤ t) :
      ((M * ⌊R⌋₊^j : ℕ) : ℝ) ≤ (m:ℝ)*R^t := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ ((m:ℝ)*R^C * R) * R^j := mul_le_mul hv
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr0) j)
        (by positivity) (by positivity)
      _ = (m:ℝ)*R^(C+1+j) := by rw [pow_add R (C+1) j, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hjt) (by positivity)
  refine ⟨hm.trans hmM, hu.trans hmM, ?_, Nat.le_floor (aux 2 T (by omega)), ?_⟩
  · calc
      _ ≤ (5*M)*U^3 := Nat.mul_le_mul_right _ (by omega)
      _ = M*(5*U^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_floor hc)
  · have h := (aux 3 L (by omega)).trans (Nat.le_ceil _)
    exact_mod_cast h
end Q484.Smooth
