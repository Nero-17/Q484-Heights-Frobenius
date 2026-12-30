import H17TorsionJet
import Q484.CrystalFull.JetModelSlopeAlgebraic
import Q484.HeightFull.ChosenTowerSlopeShort
import Q484.HeightFull.ChosenJinAbscissa
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Height Q484.HeightFull Q484.Signed.Direct
set_option maxHeartbeats 3000000

theorem hp17SlopeCoherent {F B : Type} [Field F] [DecidableEq F] [CharZero F] [AddCommGroup B]
    (D : WeierstrassCurve.Affine F) (M : WeierstrassCurve F) [M.IsElliptic] [D.IsElliptic]
    {N : ℕ} [NeZero N]
    (a1 : D.a₁ = 0) (a2 : D.a₂ = 0) (a3 : D.a₃ = 0)
    (a4 : D.a₄ = -M.c₄/48) (a6 : D.a₆ = -M.c₆/864)
    (φ : B ≃+ D.Point) (coords : killedBy N B ≃+ ZMod N × ZMod N) :
    let χ := gridModelEquiv M.toAffine D a1 a2 a3 a4 a6
    let e := centerRestrict N χ
    ∃ b₀ : M.toAffine.Point → F,
    JetModelSlopeLaw M M (AddEquiv.refl (killedBy N M.toAffine.Point)) b₀ ∧
    JetModelSlopeLaw D M e (b₀ ∘ χ.symm) ∧
    ∀ (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
      (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (g : F →+* L),
    ¬ p ∣ N → ‖g M.a₁‖ ≤ 1 → ‖g M.a₂‖ ≤ 1 → ‖g M.a₃‖ ≤ 1 →
    ‖g M.a₄‖ ≤ 1 → ‖g M.a₆‖ ≤ 1 →
    let E := M.map g
    let g₂ := 2 * (6 * (E.b₂ / 12)^2 - E.b₄)
    ∃ W T : PowerSeries L, LongWEquation E W ∧
      InfinityChart E (X^3 * W) ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∀ (ι : Type) (R : ι → B) (pt : ι → L) (n m : ℕ),
      (∀ i, N • R i = 0) → (∀ i, φ (R i) ≠ 0) →
      (∀ i, ‖pt i‖ ≤ ((p : ℝ)^6)⁻¹) →
      let u := fun i => g ((n:F)/N) * pt i
      let v := fun i => g ((m:F)/N) * pt i
      let x := fun i => g (affineCoords M.toAffine (jetLabelPoint e (φ (R i))) false + M.b₂ / 12)
      let y := fun i => g (2 * affineCoords M.toAffine (jetLabelPoint e (φ (R i))) true +
        M.a₁ * affineCoords M.toAffine (jetLabelPoint e (φ (R i))) false + M.a₃)
      let b := fun i => g (b₀ (χ.symm (φ (R i))))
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
  intro χ e
  have card : Nat.card (killedBy N D.Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N φ).symm.trans coords).toEquiv, Nat.card_prod,
      Nat.card_eq_fintype_card, ZMod.card, pow_two]
  have cardM : Nat.card (killedBy N M.toAffine.Point) = N^2 :=
    (Nat.card_congr e.toEquiv).trans card
  obtain ⟨b₀, law₀⟩ := jetModelSlope_algebraic M M
    (AddEquiv.refl (killedBy N M.toAffine.Point)) (NeZero.pos N) cardM
  have law := chosenTowerSlopeShort D M χ b₀ law₀
  refine ⟨b₀, law₀, law, ?_⟩
  intro L instField instChar instComplete instUltra p instPrime instAlgebra g cop h1 h2 h3 h4 h6 E g₂
  obtain ⟨W, T, hw, chart, flow, bound⟩ := hp17TorsionModel D M e
    (b₀ ∘ χ.symm) law p g (NeZero.pos N) cop card h1 h2 h3 h4 h6
  refine ⟨W, T, hw, chart, flow, ?_⟩
  intro ι R pt n m kill nz hz u v
  exact bound ι (fun i => φ (R i)) u v
    (fun i => by rw [← map_nsmul, kill i, map_zero]) nz
    (fun i => chosenJinSmall p cop n g pt i (hz i))
    (fun i => chosenJinSmall p cop m g pt i (hz i))
end Q484.Native1421
