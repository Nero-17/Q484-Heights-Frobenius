import H17ActualJet
import Q484.HeightFull.HValueJetLong
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Height
set_option maxHeartbeats 3000000

theorem hp17TorsionModel {k F L : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F]
    [CharZero F] [NormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
    (D : WeierstrassCurve k) (M : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (β : D.toAffine.Point → F) (law : JetModelSlopeLaw D M e β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (pos : 0 < N) (cop : ¬ p ∣ N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1) :
    let E := M.map g
    let g₂ := 2 * (6 * (E.b₂ / 12)^2 - E.b₄)
    ∃ W T : PowerSeries L, LongWEquation E W ∧
      InfinityChart E (X^3 * W) ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∀ (ι : Type) (R : ι → D.toAffine.Point) (u v : ι → L),
      (∀ i, N • R i = 0) → (∀ i, R i ≠ 0) →
      (∀ i, ‖u i‖ ≤ ((p : ℝ)^6)⁻¹) → (∀ i, ‖v i‖ ≤ ((p : ℝ)^6)⁻¹) →
      let x := fun i => g (affineCoords M.toAffine (jetLabelPoint e (R i)) false + M.b₂ / 12)
      let y := fun i => g (2 * affineCoords M.toAffine (jetLabelPoint e (R i)) true +
        M.a₁ * affineCoords M.toAffine (jetLabelPoint e (R i)) false + M.a₃)
      let b := fun i => g (β (R i))
      let U := longX W⁻¹ T E.b₂
      let S := scalarSeries U
      let P := fun i => hp145Translated g₂ (initialX (x i) (y i) (b i) g₂)
        (initialY (x i) (y i) (b i) g₂) (initialB (x i) (y i) (b i) g₂) (u i) (v i)
      S * (X * sigmaSeries U) = X * sSeries U ∧
      (∀ Y : PowerSeries L, Y * (X * sigmaSeries U) = X * sSeries U → Y = S) ∧
      ∀ i, ∀ q : L, ‖q‖ < ((p : ℝ)^5)⁻¹ →
        Summable (fun n : ℕ => ‖coeff n (S * P i) * q ^ n‖) ∧
        Summable (fun n : ℕ => ‖coeff n (S * P i)⁻¹ * q ^ n‖) ∧
        hValue (S * P i)⁻¹ q * hValue (S * P i) q = 1 ∧
        hValue (S * P i)⁻¹ q = (hValue (S * P i) q)⁻¹ ∧
        hValue (S * P i) q ≠ 0 ∧ hValue (S * P i)⁻¹ q ≠ 0 := by
  intro E g₂
  obtain ⟨W,T,hw,hc,hflow,hopen⟩ := hp17InitialModel p E h1 h2 h3 h4 h6
  refine ⟨W,T,hw,hc,hflow,?_⟩
  intro ι R u v kill nz hu hv x y b
  have bd (i : ι) := jet_torsion_xyz_long D M e β law p g pos cop card h1 h2 h3 h4 h6
    (R i) (kill i) (nz i)
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  exact hopen ι x y b u v
    (fun i => (bd i).1.trans (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3)))
    (fun i => (bd i).2.1.trans (one_le_pow₀ (one_le_pow₀ hp1)))
    (fun i => (bd i).2.2.trans (le_self_pow₀ hp1 (by decide : (3 : ℕ) ≠ 0))) hu hv

end Q484.Native1421
