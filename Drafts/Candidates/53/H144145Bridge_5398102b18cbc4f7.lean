import Q484Recovery140Unit
import Q484Recovery144Cond
import Q484Recovery145Cond
import N17HPInnerHJetMatch

namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]

def hp144Param (U : PowerSeries K) : PowerSeries K :=
  (-(C (2 : K) * U)) * (X * PowerSeries.derivative U - C (2 : K) * U)⁻¹

def hp144Sigma (U : PowerSeries K) : PowerSeries K :=
  n17Exp (hp140UnitLogSigma U)

theorem hp144TrueQuotient (U : PowerSeries K) (hU : constantCoeff U = 1)
    {A : ℝ} (ha : 0 ≤ A)
    (bp : ∀ n, ‖coeff n (hp144Param U)‖ ≤ A ^ n)
    (bv : ∀ n, ‖coeff n (hp144Sigma U)‖ ≤ A ^ n) :
    let W := hp140UnitScalar U
    W * (X * hp144Sigma U) = X * hp144Param U ∧
    (∀ Y : PowerSeries K, Y * (X * hp144Sigma U) = X * hp144Param U → Y = W) ∧
    constantCoeff W = 1 ∧ (∀ n, ‖coeff n W‖ ≤ A ^ n) ∧
    ∀ n, ‖coeff n W⁻¹‖ ≤ A ^ n := by
  have hz : constantCoeff (hp140UnitLogSigma U) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp140UnitLogSigma, coeff_mk]
    simp
  have hv : constantCoeff (hp144Sigma U) = 1 := by
    unfold hp144Sigma n17Exp
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hz,
      constantCoeff_exp, map_one]
  have hp := hp140UnitScalar_one U (hU.trans_ne one_ne_zero)
  change constantCoeff (hp144Param U * (hp144Sigma U)⁻¹) = 1 at hp
  rw [map_mul, PowerSeries.constantCoeff_inv, hv, inv_one, mul_one] at hp
  obtain ⟨W, hw, hu, hc, hb, hi⟩ := recovery144_divide _ _ hp hv ha bp bv
  have hmul : hp140UnitScalar U * (X * hp144Sigma U) = X * hp144Param U := by
    change hp144Param U * (hp144Sigma U)⁻¹ * (X * hp144Sigma U) = _
    calc
      _ = X * hp144Param U * (hp144Sigma U * (hp144Sigma U)⁻¹) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ (hv.trans_ne one_ne_zero), mul_one]
  have hwEq := hu _ hmul
  subst W
  exact ⟨hw, hu, hc, hb, hi⟩

def hp145Translated (g : K) (F G H : ℕ → K) (u v : K) : PowerSeries K :=
  n17Exp (n17Inner g ![jetShift F u 0, jetShift G u 0, jetShiftB H u v 0])

theorem hp145TranslatedRadius {ι : Type*} (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (U : PowerSeries K) (hU : constantCoeff U = 1)
    (g : K) (F G H : ι → ℕ → K) (u v : ι → K)
    (jet : ∀ i, HJet (F i) (G i) (H i) g)
    (hx : ∀ i, ‖F i 0‖ ≤ (p : ℝ)^3)
    (hy : ∀ i, ‖G i 0‖ ≤ ((p : ℝ)^3)^2)
    (hb : ∀ i, ‖H i 0‖ ≤ (p : ℝ)^3) (hg : ‖g / 2‖ ≤ ((p : ℝ)^3)^3)
    (hu : ∀ i, ‖u i‖ ≤ ((p : ℝ)^6)⁻¹) (hv : ∀ i, ‖v i‖ ≤ ((p : ℝ)^6)⁻¹)
    (A B : ℝ) (ha : 0 ≤ A)
    (bp : ∀ n, ‖coeff n (hp144Param U)‖ ≤ A ^ n)
    (bs : ∀ n, ‖coeff n (hp144Sigma U)‖ ≤ A ^ n)
    (be : ∀ i n, ‖coeff n (hExpSeries (hJetKernel (jetShift (F i) (u i))
      (jetShiftB (H i) (u i) (v i) 0)))‖ ≤ B ^ n) :
    let W := hp140UnitScalar U
    let E := fun i => hp145Translated g (F i) (G i) (H i) (u i) (v i)
    let D := max 1 (max A B)
    W * (X * hp144Sigma U) = X * hp144Param U ∧
    (∀ Y : PowerSeries K, Y * (X * hp144Sigma U) = X * hp144Param U → Y = W) ∧
    ∃ r : ℝ, 0 < r ∧ r = D⁻¹ ∧ ∀ i n,
      ‖coeff n (W * E i)‖ ≤ D^n ∧ ‖coeff n (W * E i)⁻¹‖ ≤ D^n ∧
      ‖coeff n (W * E i)‖ * r^n ≤ 1 ∧ ‖coeff n (W * E i)⁻¹‖ * r^n ≤ 1 := by
  intro W E D
  obtain ⟨hw, huniq, hc, bw, _⟩ := hp144TrueQuotient U hU ha bp bs
  have he : ∀ i, constantCoeff (E i) = 1 := by
    intro i
    exact (recovery140_unit_hp_actual g
      ![jetShift (F i) (u i) 0, jetShift (G i) (u i) 0, jetShiftB (H i) (u i) (v i) 0]
      U (hU.trans_ne one_ne_zero)).2.1
  have bound : ∀ i n, ‖coeff n (E i)‖ ≤ B^n := by
    intro i n
    have matchE := (n17HPTranslatedMatch p (jet i) (hx i) (hy i) (hb i) hg (hu i) (hv i)).2.2
    change E i = _ at matchE
    rw [matchE]
    exact be i n
  exact ⟨hw, huniq, recovery145Cond (fun _ : ι => W) E A B (fun _ => hc)
    he (fun _ => bw) bound⟩

end
end Q484.Native1421
