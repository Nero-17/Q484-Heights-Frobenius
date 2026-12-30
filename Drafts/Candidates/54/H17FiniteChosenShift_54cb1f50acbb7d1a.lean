import Q484.HeightFull.ChosenTowerLocalBase
import H17TorsionJet
import H17FiniteBad
import H17SlopeCoherent
namespace Q484.Native1421
open Q484.Upper Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Height Q484.HeightFull Q484.Signed.Direct
set_option maxHeartbeats 3000000

theorem hp17FiniteChosenShift {F B : Type} [Field F] [DecidableEq F] [NumberField F] [AddCommGroup B]
    (D : WeierstrassCurve.Affine F) (M : WeierstrassCurve F) [M.IsElliptic] [D.IsElliptic]
    : ∃ bad : Finset ℕ, (∀ p ∈ bad, Nat.Prime p) ∧
    ∀ {N : ℕ} [NeZero N]
    (a1 : D.a₁ = 0) (a2 : D.a₂ = 0) (a3 : D.a₃ = 0)
    (a4 : D.a₄ = -M.c₄/48) (a6 : D.a₆ = -M.c₆/864)
    (φ : B ≃+ D.Point) (coords : killedBy N B ≃+ ZMod N × ZMod N),
    let χ := gridModelEquiv M.toAffine D a1 a2 a3 a4 a6
    let e := centerRestrict N χ
    ∃ b₀ : M.toAffine.Point → F,
    JetModelSlopeLaw M M (AddEquiv.refl (killedBy N M.toAffine.Point)) b₀ ∧
    JetModelSlopeLaw D M e (b₀ ∘ χ.symm) ∧
    ∀ (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
      (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (g : F →+* L),
    p ∉ bad ∪ N.primeFactors →
    let E := M.map g
    let g₂ := 2 * (6 * (E.b₂ / 12)^2 - E.b₄)
    ∃ W T : PowerSeries L, LongWEquation E W ∧
      InfinityChart E (X^3 * W) ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∀ (ι : Type) [LinearOrder ι] [Fintype ι] {d : ℕ}
        [Fintype (Col ι (PairIndex ι))] [DecidableEq (Col ι (PairIndex ι))]
        (columns : Fin d ≃ Col ι (PairIndex ι)) (coordinates : B → Fin 3 → F)
        (root : ZMod N → F) (n : ℕ) (z : MarkParam ι (PairIndex ι) → L)
        (w : Multiplicative (Fin d → ZMod N)),
      (∀ j, ‖z (.inl j)‖ ≤ ((p : ℝ)^39)⁻¹) →
      let labels := fun _ : PsiAxis ι => coords
      let point := chosenManyGeneratorPoint columns labels (fun _ => coordinates) root w
      let R := fun i : ι => chosenManyGeneratorBase labels (w.toAdd ∘ columns.symm) (.inl i)
      (∀ i, N • R i = 0) → (∀ i, φ (R i) ≠ 0) →
      let u := fun i => chosenShiftBase point g n z i 0
      let v := fun i => chosenShiftBase point g n z i 1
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
  obtain ⟨bad, primes, outside⟩ := hp17FiniteBad M 1 Nat.one_pos
  refine ⟨bad, primes, ?_⟩
  intro N level a1 a2 a3 a4 a6 φ coords χ e
  obtain ⟨b₀, law₀, law, _⟩ := hp17SlopeCoherent D M a1 a2 a3 a4 a6 φ coords
  refine ⟨b₀, law₀, law, ?_⟩
  intro L instField instChar instComplete instUltra p instPrime instAlgebra g good
  have atModel : p ∉ bad := fun h => good (Finset.mem_union.mpr (.inl h))
  have cop : ¬ p ∣ N := fun h => good (Finset.mem_union.mpr (.inr
    (Nat.mem_primeFactors.mpr ⟨instPrime.out, h, NeZero.ne N⟩)))
  obtain ⟨h1, h2, h3, h4, h6⟩ := (outside p atModel).2 L g
  have card : Nat.card (killedBy N D.Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N φ).symm.trans coords).toEquiv, Nat.card_prod,
      Nat.card_eq_fintype_card, ZMod.card, pow_two]
  obtain ⟨W, T, hw, chart, flow, bound⟩ := hp17TorsionModel D M e
    (b₀ ∘ χ.symm) law p g (NeZero.pos N) cop card h1 h2 h3 h4 h6
  intro E g₂
  refine ⟨W, T, hw, chart, flow, ?_⟩
  intro ι ord fin d cols dec columns coordinates root n z w hz labels point R kill nz u v
  have small := (chosenTowerLocalBase p cop columns coords coordinates root g n z hz w).1
  exact bound ι (fun i => φ (R i)) u v
    (fun i => by rw [← map_nsmul, kill i, map_zero]) nz
    (fun i => small i 0) (fun i => small i 1)
end Q484.Native1421
