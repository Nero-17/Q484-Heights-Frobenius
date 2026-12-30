import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5ShiftBound30 (N s n : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (hn : 2 * (n : ℝ) ≤ R) (hs : s = Nat.log 2 ⌊(N : ℝ) / R^20⌋₊) :
    (s = 0 → ¬ ∃ r : ℕ, r < s) ∧
    ∀ r : ℕ, r < s → ∀ a ∈ Finset.range (2*n+1),
      4 * |(2 : ℝ)^r * ((a : ℝ) - n)| * R^19 ≤ N := by
  refine ⟨by omega, ?_⟩
  intro r hr a ha
  rw [hs] at hr
  rw [Finset.mem_range] at ha
  have hp : 0 < R := by linarith
  have hz : ⌊(N : ℝ) / R^20⌋₊ ≠ 0 := by
    intro he
    rw [he, Nat.log_zero_right] at hr
    omega
  have hw : (2 : ℕ)^(r+1) ≤ ⌊(N : ℝ) / R^20⌋₊ :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr).trans
      (Nat.pow_log_le_self 2 hz)
  have ht : (2 : ℝ)^(r+1) * R^20 ≤ N := by
    apply (le_div_iff₀ (by positivity : 0 < R^20)).mp
    exact le_trans (by exact_mod_cast hw :
      (2 : ℝ)^(r+1) ≤ (⌊(N : ℝ) / R^20⌋₊ : ℝ)) (Nat.floor_le (by positivity))
  have hle : (a : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show a ≤ 2*n by omega)
  have hab : |(a : ℝ) - n| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^r)]
  calc
    _ ≤ 4 * ((2 : ℝ)^r * (R / 2)) * R^19 := by gcongr
    _ = (2 : ℝ)^(r+1) * R^20 := by ring
    _ ≤ N := ht

end Q484.Unnumbered20
