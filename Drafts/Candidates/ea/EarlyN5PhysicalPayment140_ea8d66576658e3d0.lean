import Q484.Scales.CoordinateGrid
namespace Q484.Smooth
open Filter Q484.Scales
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem earlyN5PhysicalPayment140 {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let R₀ := smoothR (m i)
      let n := ⌊gridY (m i)^3/2⌋₊
      12 ≤ R₀ ∧ 2 ≤ ⌈R₀⌉₊ ∧ R₀ ≤ (⌈R₀⌉₊ : ℝ) ∧
      0 < ⌊R₀⌋₊ ∧ (⌊R₀⌋₊ : ℝ) ≤ R₀ ∧
      ∀ dim err : ℕ, (err : ℝ) * R₀^3 ≤ dim →
        err ≤ dim / ⌊R₀⌋₊^3 ∧
        (2*n+1)*(k*(3*2^k)*(dim / ⌊R₀⌋₊^3)) ≤ dim/(8*U^500) := by
  filter_upwards [h.coordinate_grid hk (by decide : 0 < 1), h.coordinate_charge_scale k,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 12)] with i hc hu hr
  intro U R₀ n
  have hR : 12 ≤ R₀ := hr
  have hs : 1 ≤ R₀ := by linarith
  have hp := zero_le_one.trans hs
  have hf : 12 ≤ ⌊R₀⌋₊ := Nat.le_floor (by norm_num; exact hR)
  have hf' : (12 : ℝ) ≤ (⌊R₀⌋₊ : ℝ) := by exact_mod_cast hf
  have hceil : (2 : ℝ) ≤ (⌈R₀⌉₊ : ℝ) :=
    (show (2 : ℝ) ≤ R₀ by linarith).trans (Nat.le_ceil _)
  refine ⟨hR, by exact_mod_cast hceil, Nat.le_ceil _, by omega, Nat.floor_le hp, ?_⟩
  intro dim err price
  constructor
  · apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < ⌊R₀⌋₊) 3)).mpr
    exact_mod_cast (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hp) 3) (Nat.cast_nonneg err)).trans price
  have hn : k*(3*2^k) ≤ U := hc.2.2.2.2.1
  have hU : 0 < U := lt_of_lt_of_le (by positivity) hn
  have hw : ((2*n+1 : ℕ) : ℝ) ≤ 2*R₀ := by
    simpa only [waveIndices, Finset.card_range] using coordinate_grid_wave_card (m i) hs
  have hn' : ((k*(3*2^k) : ℕ) : ℝ) ≤ U := by exact_mod_cast hn
  have pay : (2*n+1)*(k*(3*2^k))*(8*U^500) ≤ ⌊R₀⌋₊^3 := by
    have bound : ((2*n+1 : ℕ) : ℝ)*((k*(3*2^k) : ℕ) : ℝ)*(8*(U:ℝ)^500) ≤
        (⌊R₀⌋₊ : ℝ)^3 := by
      calc
        _ ≤ 2*R₀*U*(8*(U:ℝ)^500) := by gcongr
        _ = R₀*(16*(U:ℝ)^501) := by rw [pow_succ (U:ℝ) 500]; ring
        _ ≤ R₀*R₀ := mul_le_mul_of_nonneg_left hu hp
        _ ≤ (2*(⌊R₀⌋₊ : ℝ))^2 := by
          rw [← sq]
          exact pow_le_pow_left₀ hp (by linarith [Nat.lt_floor_add_one R₀]) 2
        _ = 4*(⌊R₀⌋₊ : ℝ)^2 := by ring
        _ ≤ (⌊R₀⌋₊ : ℝ)^3 := by
          rw [pow_succ' (⌊R₀⌋₊ : ℝ) 2]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact_mod_cast bound
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*U^500)).mpr
  calc
    _ = (dim / ⌊R₀⌋₊^3)*((2*n+1)*(k*(3*2^k))*(8*U^500)) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_left _ pay).trans (Nat.div_mul_le_self dim _)
end Q484.Smooth
