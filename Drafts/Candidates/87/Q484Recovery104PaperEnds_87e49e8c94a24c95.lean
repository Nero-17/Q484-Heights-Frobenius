import Q484Recovery104EndQuarter
import Q484.Scales.TensorScale

namespace Q484.Scales
open Filter Q484.Compression
set_option maxHeartbeats 4000000

theorem recovery104PaperEnds {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (C : ℕ) :
    ∀ᶠ i in atTop, ∀ (X : Type) [Fintype X] (a s : ℕ) (M R : ℝ),
    let U := auxU k (m i)
    let q := ⌈(m i : ℝ) * smoothR (m i)^C⌉₊
    let bits := ⌈(m i : ℝ) * smoothR (m i)^(C+1)⌉₊
    let cap := (Fintype.card X : ℝ)^(a*s) * M^(a*s)
    let e := 2 / (2 : ℝ)^bits
    1 ≤ M →
    (Fintype.card X : ℝ)^2 * cap * (4*R+4) ≤ (2 : ℝ)^q →
    q + (U^400+U+2) ≤ bits ∧
    (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (e * cap) * (R + e)) +
      (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (R * cap) * e) ≤
        1 / (2 : ℝ)^(U^400+U+2) := by
  filter_upwards [h.grid_scales hk, h.m_top.eventually (eventually_ge_atTop 1)] with i hg hm
  intro X inst a s M R U q bits cap e hM hsize
  obtain ⟨hu, _, _, _, _, _, hg'⟩ := hg
  rw [gridY_cube] at hg'
  have hU : (1024 : ℝ) ≤ U := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ U := by linarith
  have hsmall : (U : ℝ) ≤ (U : ℝ)^400 := by
    simpa using pow_le_pow_right₀ h1 (show 1 ≤ (400 : ℕ) by decide)
  have hbig : (U : ℝ)^400 * U ≤ smoothR (m i) := by
    rw [← pow_succ]
    exact (pow_le_pow_right₀ h1 (show 401 ≤ (1203 : ℕ) by decide)).trans hg'
  have hroom : (U : ℝ)^400 + U + 4 ≤ smoothR (m i) := by
    linarith [mul_le_mul_of_nonneg_left hU (pow_nonneg (Nat.cast_nonneg (α := ℝ) U) 400)]
  have hbase : 1 ≤ (m i : ℝ) * smoothR (m i)^C :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (one_le_pow₀ (by linarith))
  have hb : q + (U^400+U+2) ≤ bits := by
    have hq : (q : ℝ) < (m i : ℝ) * smoothR (m i)^C + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hb' : (m i : ℝ) * smoothR (m i)^C * smoothR (m i) ≤ (bits : ℝ) := by
      rw [mul_assoc, ← pow_succ]
      exact Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ smoothR (m i) - 1 by linarith)
    have : (q : ℝ) + ((U : ℝ)^400 + U + 2) ≤ (bits : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hb, recovery104EndQuarter (X := X) s a U bits q M R hM hb hsize⟩

end Q484.Scales
