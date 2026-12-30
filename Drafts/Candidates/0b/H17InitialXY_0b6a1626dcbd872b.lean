import Q484.HeightFull.LongTorsionPoint
import Q484.HeightDisk.YSeries

namespace Q484.Native1421
open Q484.Crystal Q484.Height Q484.HeightDisk

set_option maxHeartbeats 1800000 in
theorem hp17InitialXY :
    ∀ {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [DecidableEq K]
      {ι : Type} (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
      (E : WeierstrassCurve K)
      (_ : ‖E.a₁‖ ≤ 1) (_ : ‖E.a₂‖ ≤ 1) (_ : ‖E.a₃‖ ≤ 1)
      (_ : ‖E.a₄‖ ≤ 1) (_ : ‖E.a₆‖ ≤ 1)
      (T : ι → E.toAffine.Point) (N : ι → ℕ),
      (∀ i, ¬ p ∣ N i) → (∀ i, N i • T i = 0) → (∀ i, T i ≠ 0) →
      (∀ i, ‖Q484.Crystal.affineCoords E.toAffine (T i) false + E.b₂ / 12‖ ≤ (p : ℝ)^3) ∧
      (∀ i, ‖2 * Q484.Crystal.affineCoords E.toAffine (T i) true +
        E.a₁ * Q484.Crystal.affineCoords E.toAffine (T i) false + E.a₃‖ ≤ ((p : ℝ)^3)^2) := by
  intro K _ _ _ _ ι p hp _ E h1 h2 h3 h4 h6 T N cop kill nz
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have integral (i : ι) : ‖affineCoords E.toAffine (T i) false‖ ≤ 1 := by
    apply torsion_long_integral E.toAffine h1 h2 h3 h4 h6 (T i) (nz i) (N i) (kill i)
    rw [← map_natCast (algebraMap ℚ_[p] K) (N i), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr (cop i))
  have add {u v : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u+v‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  have mul {u v : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u*v‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hu (norm_nonneg _) hv
  have pw {u : K} (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖u^n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hu
  have four : ‖(4 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
  constructor
  · intro i
    have hb : ‖E.b₂‖ ≤ 1 := by
      rw [WeierstrassCurve.b₂]
      exact add (pw h1 _) (mul four h2)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((integral i).trans (one_le_pow₀ hp1))
      ((norm_b₂_div_twelve p _ hb).trans (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3))))
  · intro i
    apply le_trans _ (one_le_pow₀ (one_le_pow₀ hp1))
    have xx := integral i
    have nt := nz i
    generalize T i = P at xx nt ⊢
    cases P with
    | zero => exact (nt rfl).elim
    | some x y h =>
      change ‖x‖ ≤ 1 at xx
      change ‖2*y+E.a₁*x+E.a₃‖ ≤ 1
      have eq : (2*y+E.a₁*x+E.a₃)^2 =
          (E.a₁*x+E.a₃)^2 + 4*(x^3+E.a₂*x^2+E.a₄*x+E.a₆) := by
        linear_combination 4 * ((E.toAffine.equation_iff ..).mp h.1)
      apply le_of_sq_le_sq _ zero_le_one
      rw [← norm_pow, eq, one_pow]
      exact add (pw (add (mul h1 xx) h3) _) (mul four
        (add (add (add (pw xx _) (mul h2 (pw xx _))) (mul h4 xx)) h6))

end Q484.Native1421
