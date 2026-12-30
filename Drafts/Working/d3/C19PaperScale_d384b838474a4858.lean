import Q484.Scales.Simultaneous
import Q484.Main.SimultaneousBudget

open Filter Q484.Scales
namespace Q484.Main

noncomputable def c19PaperL (A₀ : ℝ) (m : ℕ) : ℕ :=
  ⌈smoothR m ^ (2 * A₀ + 5)⌉₊

theorem c19PaperSmall (A₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (C d : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      ((C * c19PaperL A₀ m ^ d : ℕ) : ℝ) < (m : ℝ) ^ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * A₀ + 5)
  filter_upwards [simultaneous_small hε C (n*d),
    smooth_top.eventually (eventually_ge_atTop 1)] with m hsmall hR
  let s := ⌈smoothR m ^ 31⌉₊ ^ 2
  have hs : smoothR m ≤ (s : ℝ) := by
    have h31 : smoothR m ≤ smoothR m ^ 31 := by
      simpa using (pow_le_pow_right₀ hR (show 1 ≤ 31 by decide))
    exact (h31.trans (Nat.le_ceil _)).trans (Nat.cast_le.mpr
      (Nat.le_self_pow (show 2 ≠ 0 by decide) _))
  have hL : c19PaperL A₀ m ≤ s ^ n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    refine (Real.rpow_le_rpow_of_exponent_le hR hn.le).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (smoothR_pos m).le hs n
  change ((C * s ^ (n*d) : ℕ) : ℝ) < (m : ℝ) ^ ε at hsmall
  rw [pow_mul] at hsmall
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left hL d))) hsmall

theorem c19PaperTestBudget {A₀ ε : ℝ} (hA : 40 < A₀) (hε : 0 < ε)
    {k : ℕ} (hk : 0 < k) (D : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      let N := m ^ k
      let q := ⌊(N : ℝ) ^ ε⌋₊
      c ≤ c19PaperL A₀ m ∧ 1 < q ∧ c19PaperL A₀ m ^ 2 ≤ q ∧
      ∀ T : ℕ, 3 * T ≤ N ^ D → 3 * (T * (c19PaperL A₀ m).choose c) < q ^ c := by
  obtain ⟨a, _, hrate⟩ := arch_rate_power ε hε
  obtain ⟨N₀, h₀⟩ := eventually_atTop.1 hrate
  let c := a * D * 2 + 1
  refine ⟨c, Nat.succ_pos _, ?_⟩
  filter_upwards [c19PaperSmall A₀ hε 1 2, eventually_ge_atTop N₀,
    smooth_top.eventually (eventually_ge_atTop (c : ℝ)),
    smooth_top.eventually (eventually_ge_atTop 1)] with m hs hm hc hr
  intro N q
  have hmN : m ≤ N := Nat.le_self_pow hk.ne' m
  obtain ⟨hq, hN⟩ := h₀ N (hm.trans hmN)
  have hL : c19PaperL A₀ m ^ 2 ≤ q := by
    apply Nat.le_floor
    rw [one_mul] at hs
    exact hs.le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hmN) hε.le)
  refine ⟨?_, hq, hL, fun T hT => simultaneous_test_budget hq hN hT hL
    (Nat.lt_succ_self _)⟩
  apply (Nat.cast_le (α := ℝ)).mp
  have hpow : smoothR m ≤ smoothR m ^ (2 * A₀ + 5) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr
      (show (1 : ℝ) ≤ 2 * A₀ + 5 by linarith)
  exact hc.trans (hpow.trans (Nat.le_ceil _))

end Q484.Main
