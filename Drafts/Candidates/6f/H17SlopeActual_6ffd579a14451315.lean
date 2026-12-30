import H17TorsionJet
import Q484.CrystalFull.JetModelSlopeAlgebraic
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Height
set_option maxHeartbeats 3000000

theorem hp17SlopeActual {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (M : WeierstrassCurve F) [M.IsElliptic] {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (pos : 0 < N) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2) :
    ∃ β : D.toAffine.Point → F, JetModelSlopeLaw D M e β ∧
    ∀ (L : Type) [NormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
      (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (g : F →+* L),
    ¬ p ∣ N → ‖g M.a₁‖ ≤ 1 → ‖g M.a₂‖ ≤ 1 → ‖g M.a₃‖ ≤ 1 →
    ‖g M.a₄‖ ≤ 1 → ‖g M.a₆‖ ≤ 1 →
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
  obtain ⟨β, law⟩ := jetModelSlope_algebraic D M e pos card
  refine ⟨β, law, ?_⟩
  intro L instField instChar instComplete instUltra p instPrime instAlgebra g cop h1 h2 h3 h4 h6
  exact hp17TorsionModel D M e β law p g pos cop card h1 h2 h3 h4 h6
end Q484.Native1421
