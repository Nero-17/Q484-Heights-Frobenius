import Q484.HeightDisk.TranslateJet
import Q484.HeightGrid.HExp

namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk

theorem hp145JetBound {K : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ u v : K} (jet : HJet x y b g₂)
    (hx : ‖x 0‖ ≤ (p : ℝ)^3) (hy : ‖y 0‖ ≤ ((p : ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p : ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p : ℝ)^3)^3)
    (hu : ‖u‖ ≤ ((p : ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p : ℝ)^6)⁻¹) (n : ℕ) :
    ‖coeff n (hExpSeries (hJetKernel (jetShift x u) (jetShiftB b u v 0)))‖ ≤
      ((p : ℝ)^5)^n := by
  obtain ⟨hj, hX, hY, hB⟩ := translateJet p jet hx hy hb hg hu hv
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hr := inv_pos.mpr (zero_lt_one.trans_le hp1)
  have hr1 := inv_le_one_of_one_le₀ hp1
  have hk := hJetKernel_bound hj (one_le_pow₀ hp1) hX hY hB hg hr hr1 (hJet_factorial p K)
  have he := hExpSeries_bound (hJetKernel_zero _ _) hk (by positivity) hr hr1
    (hJet_factorial p K) n
  simpa only [div_inv_eq_mul, ← pow_succ] using he

end Q484.Native1421
