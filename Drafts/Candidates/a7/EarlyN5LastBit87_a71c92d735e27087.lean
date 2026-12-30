import Q484.Tensor.SampledLoss
namespace Q484.Smooth
open Q484.Upper
set_option maxHeartbeats 1200000
theorem earlyN5LastBit87 {H n N s r : ℕ} {x ρ R : ℝ}
    (hns : 0 < n*s) (hx : x^3 = R) (hR : 0 < R)
    (hdy : (2:ℝ)^s * R^20 ≤ N)
    (hr : ∀ t : Fin (n*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2:ℝ)^(waveBit t)) * (N:ℝ)^(n-1)) +
        (waveIndices x).card * ρ ≤ (r:ℝ)) :
    H * ((8 * (1/x) * N + 4 * (2:ℝ)^(s-1)) * (N:ℝ)^(n-1)) +
      (waveIndices x).card * ρ ≤ (r:ℝ) ∧
    ∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2:ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      2 * R^19 * (u.natAbs:ℝ) ≤ N := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at hns)
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h => by simp [h] at hns)
  let last : Fin (n*s) × Bool :=
    (finProdFinEquiv (⟨0, hn⟩, (⟨s-1, by omega⟩ : Fin s)), false)
  have he : waveBit last = s-1 := by simp [waveBit, last]
  constructor
  · simpa only [he] using hr last
  intro t u hu
  have ha := maxWaveRadius x t u hu
  rw [hx] at ha
  have hb : (u.natAbs : ℝ) ≤ (2:ℝ)^(s-1) * (⌊R/2⌋₊:ℝ) := by exact_mod_cast ha
  have hc : (u.natAbs : ℝ) ≤ (2:ℝ)^s * (R/2) :=
    hb.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1))
      (Nat.floor_le (by positivity)) (by positivity) (by positivity))
  calc
    _ ≤ 2 * R^19 * ((2:ℝ)^s * (R/2)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (2:ℝ)^s * R^20 := by ring
    _ ≤ _ := hdy
end Q484.Smooth

namespace Q484.Smooth
open Q484.Upper Q484.Tensor
theorem earlyN5SampledLoss87 {σ Λ I X : Type} [DecidableEq σ] [Fintype Λ] [Fintype I] [Fintype X]
    (full : Finset σ) {H m N b n k s : ℕ} [NeZero N]
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (e₀ : (X × (Fin k → Fin N)) ≃ Fin H × (↥full → Fin m × Λ))
    (hn : n = b * full.card) (hm : m * Fintype.card Λ = N ^ b)
    (hi : 0 < Fintype.card I) (x : ℝ) (rr : ℕ) (ρ R : ℝ)
    (hx : x^3 = R) (hr : 1 ≤ R) (hdy : (2:ℝ)^s * R^20 ≤ N)
    (budget : (1 / (2 * R^19)) + k*((2:ℝ)^k*(k*(m:ℝ))) / N +
      k*(3*(2:ℝ)^k)*((rr:ℝ)/Fintype.card I) ≤ ρ/Fintype.card I) :
    let loss := fun u : ℤ =>
      H * (Fintype.card (Fin n → Fin N) * u.natAbs +
        (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
      k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
        k * (3 * 2^k) * rr * N
    (∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      u.natAbs < N) ∧
    (∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (loss u : ℝ) ≤ ρ * N) := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hp : 0 < R := zero_lt_one.trans_le hr
  have hcap : (((2^(s-1)*⌊x^3/2⌋₊ : ℕ) : ℝ)) / N ≤ 1 / (2 * R^19) := by
    rw [div_le_div_iff₀ hN (by positivity), one_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, hx]
    calc
      _ ≤ ((2:ℝ)^s * (R/2)) * (2 * R^19) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1))
          (Nat.floor_le (by positivity)) (by positivity) (by positivity)) (by positivity)
      _ = (2:ℝ)^s * R^20 := by ring
      _ ≤ _ := hdy
  have hlt : 1 / (2 * R^19) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [one_le_pow₀ hr (n := 19)]
  have hrad : 2^(s-1)*⌊x^3/2⌋₊ < N := by
    have hh := (div_lt_iff₀ hN).mp (hcap.trans_lt hlt)
    rw [one_mul] at hh
    exact_mod_cast hh
  apply sampledLoss (s := s) full e e₀ hn hm hi x rr ρ hrad
  rw [add_div]
  exact (add_le_add (add_le_add hcap le_rfl) le_rfl).trans budget
end Q484.Smooth
