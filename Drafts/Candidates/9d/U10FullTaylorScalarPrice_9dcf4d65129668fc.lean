import Q484.Scales.Absorption
import Q484.MixedSlots.ThreeGridExpansion

open Q484.Scales MvPolynomial
set_option maxHeartbeats 2800000
theorem Q484.ChartPhysical.u10FullTaylorScalarPrice :
open Q484.Scales MvPolynomial in
∀ {K Vars ι Ω : Type} [Field K]
  (q : Ω → MvPolynomial (Vars ⊕ ι) K) (m s b D : ℕ) (H u : ℝ),
  let R := smoothR m
  let J := jetOrder m
  4 ≤ R → 40 ≤ u → (m : ℝ) ≤ (2 : ℝ)^R →
  J ≤ m^2 → (J : ℝ) ≤ 2 * (m : ℝ) * R^40 →
  (s : ℝ) ≤ (2 : ℝ)^R → (D : ℝ) ≤ R → 1 ≤ H → H ≤ (2 : ℝ)^R →
  (b : ℝ) ≤ (2 : ℝ)^((m : ℝ) * R^u) →
  (∀ t, ((q t).totalDegree : ℝ) ≤ (m : ℝ) * R^u) →
  ∀ t, ((J.factorial * s^J * b : ℕ):ℝ) * H^((q t).totalDegree + J*D) ≤
    (2 : ℝ)^((m : ℝ) * R^(u+3)) := by
  intro K Vars ι Ω _ q m s b D H u R J hR hu hm hj hjet hs hd hH hw hb hq t
  have hr : 0 < R := by linarith
  have hpow : R ^ (40 : ℕ) ≤ R ^ u := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; exact hu)
  have hj' : (J : ℝ) ≤ 2 * (m : ℝ) * R ^ u :=
    hjet.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hj₂ : (J : ℝ) ≤ ((2:ℝ)^R)^2 :=
    le_trans (show (J:ℝ) ≤ (m:ℝ)^2 by exact_mod_cast hj)
      (pow_le_pow_left₀ (by positivity) hm 2)
  have hf : (J.factorial : ℝ) ≤ (((2:ℝ)^R)^2)^J :=
    le_trans (show (J.factorial:ℝ) ≤ (J:ℝ)^J by exact_mod_cast Nat.factorial_le_pow J)
      (pow_le_pow_left₀ (by positivity) hj₂ J)
  have he : ((q t).totalDegree : ℝ) + (J:ℝ) * D ≤
      (m:ℝ) * R^u + 2 * (m:ℝ) * R^u * R :=
    add_le_add (hq t) (mul_le_mul hj' hd (by positivity) (by positivity))
  have hp : 7 * R + 1 + 2 * R^2 ≤ R^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R^2 + 2*R + 1 by positivity)]
  push_cast
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul hf
    (pow_le_pow_left₀ (by positivity) hs J) (by positivity) (by positivity)) hb
    (by positivity) (by positivity)) (pow_le_pow_left₀ (by linarith) hw _)
    (by positivity) (by positivity)) ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  simp only [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [Real.rpow_add hr, Real.rpow_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (m:ℝ)*R^u by positivity),
    mul_le_mul_of_nonneg_left hj' hr.le, mul_le_mul_of_nonneg_left he hr.le]
