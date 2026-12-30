import H144145Bridge
import Q484Recovery143Cond
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1200000

theorem hp143CommonOpenDisk {ι : Type*} (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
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
    ∃ r : ℝ, 0 < r ∧ r = D⁻¹ ∧ ∀ i, ∀ q : K, ‖q‖ < r →
      Summable (fun n : ℕ => ‖coeff n (W * E i) * q ^ n‖) ∧
      Summable (fun n : ℕ => ‖coeff n (W * E i)⁻¹ * q ^ n‖) ∧
      hValue (W * E i)⁻¹ q * hValue (W * E i) q = 1 ∧
      hValue (W * E i)⁻¹ q = (hValue (W * E i) q)⁻¹ ∧
      hValue (W * E i) q ≠ 0 ∧ hValue (W * E i)⁻¹ q ≠ 0 := by
  intro W E D
  obtain ⟨_, _, r, hr, hrD, _⟩ :=
    hp145TranslatedRadius p U hU g F G H u v jet hx hy hb hg hu hv A B ha bp bs be
  refine ⟨r, hr, hrD, ?_⟩
  intro i q hq
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hprod : D * ‖q‖ < 1 := by
    rw [hrD] at hq
    exact (mul_lt_mul_of_pos_left hq hd).trans_eq (mul_inv_cancel₀ (ne_of_gt hd))
  have hscalar : constantCoeff W = 1 := hp140UnitScalar_one U (hU.trans_ne one_ne_zero)
  have he : constantCoeff (E i) = 1 :=
    (recovery140_unit_hp_actual g
      ![jetShift (F i) (u i) 0, jetShift (G i) (u i) 0, jetShiftB (H i) (u i) (v i) 0]
      U (hU.trans_ne one_ne_zero)).2.1
  have hW : ∀ n, ‖coeff n W‖ ≤ D ^ n := by
    have hle : A ≤ D := (le_max_left A B).trans (le_max_right 1 _)
    intro n
    exact ((hp144TrueQuotient U hU ha bp bs).2.2.2.1 n).trans (pow_le_pow_left₀ ha hle n)
  have hE : ∀ n, ‖coeff n (E i)‖ ≤ D ^ n := by
    have eq := (n17HPTranslatedMatch p (jet i) (hx i) (hy i) (hb i) hg (hu i) (hv i)).2.2
    change E i = _ at eq
    have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (be i 1)
    have hle : B ≤ D := (le_max_right A B).trans (le_max_right 1 _)
    intro n
    rw [eq]
    exact (be i n).trans (pow_le_pow_left₀ hB hle n)
  exact hpSeries_common_disk W (E i) hscalar he hd.le hW hE q hprod
end
end Q484.Native1421
