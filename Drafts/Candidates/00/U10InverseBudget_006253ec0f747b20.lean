import Q484.CompareFull.PrincipalNorm
import Q484.Scales.Paper
import Q484.Scales.PaperDefs
import Q484.Smooth.SimplexInterpolationNorm

open Q484.CompareFull Q484.Scales Q484.Smooth Filter
open scoped Classical

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Mixed.u10InverseBudget :
    ∀ {seq deg : ℕ → ℕ}, Q484.Scales.PaperScale seq deg →
        ∀ {k : ℕ}, 0 < k → ∀ (d power : ℕ),
        ∀ᶠ i in Filter.atTop,
          let m := seq i
          let R := Q484.Scales.smoothR m
          let N := m ^ k
          let J := Q484.Scales.jetOrder m
          let B := (m : ℝ) ^ power
          let H := Real.log (1 + (d : ℝ) * (B * ((N : ℝ) + (N : ℝ) * J)))
          let cap := (2 : ℝ) ^ ((m : ℝ) * R ^ 45)
          Nonempty (Fin ⌈Q484.Scales.X m ^ 3⌉₊) →
          (((J * N)^d : ℕ) : ℝ) ≤ cap ∧
          Q484.Smooth.simplexLoss d J B ≤ cap ∧
          Real.exp ((J : ℝ) * H) ≤ cap
    := by
  intro seq deg scale k hk d power
  filter_upwards [principalNorm scale hk d (power : ℝ),
    scale.m_top.eventually (eventually_ge_atTop 1)] with i hp hm
  intro m R N J B H cap hβ
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hb : 1 ≤ B := one_le_pow₀ hm1
  have hb0 := zero_le_one.trans hb
  have hpow : B ≤ (m : ℝ) ^ (power : ℝ) := by rw [Real.rpow_natCast]; exact le_rfl
  obtain ⟨_, _, hj, hr, _, he, hprod, _⟩ :=
    hp (B := B) (b := 0) hb hpow le_rfl (hb0.trans hpow)
  let n := Fintype.card (Fin k × Fin ⌈X m ^ 3⌉₊)
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin ⌈X m ^ 3⌉₊) := hβ
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hN : 1 ≤ N := one_le_pow₀ (show 1 ≤ m from hm)
  have hf : 1 ≤ (J * N) ^ d :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (show 1 ≤ J from hj) hN)
  have hf' : (1 : ℝ) ≤ (((J * N) ^ d : ℕ) : ℝ) := by exact_mod_cast hf
  have hsize : (J * N) ^ d ≤ (J ^ d * N ^ d) ^ n := by
    rw [← mul_pow]
    exact le_self_pow₀ hf hn
  have hL : 1 ≤ simplexLoss d J B := by
    unfold simplexLoss
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · apply one_le_pow₀
        linarith [Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) d]
      · exact one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    · exact one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hx : 1 ≤ Real.exp ((J : ℝ) * R ^ 2) ^ n :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity))
  have total : (((J * N) ^ d : ℕ) : ℝ) *
      (Real.exp ((J : ℝ) * R ^ 2) ^ n * simplexLoss d J B ^ n) ≤ cap :=
    hprod _ hsize
  refine ⟨(le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hL))).trans total, ?_, ?_⟩
  · exact (le_self_pow₀ hL hn).trans
      ((le_mul_of_one_le_left (by positivity) hx).trans
        ((le_mul_of_one_le_left (by positivity) hf').trans total))
  · have hlog : H ≤ R ^ 2 := (Real.log_le_iff_le_exp (by positivity)).mpr hr
    exact (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg J))).trans he
