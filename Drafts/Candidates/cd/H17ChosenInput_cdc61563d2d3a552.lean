import H17ChosenTransport
import Q484.HeightFull.N7HallSubfamilyActual
namespace Q484.Native1421
open Q484.Upper Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Height Q484.HeightFull Q484.Signed.Direct Q484.JointCrystal Q484.HeightGrid.Direct Q484.Signed Q484.FourierCut Q484.Criterion Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

theorem hp17ChosenInput {K F B : Type} [Field K] [CharZero K] [Field F] [DecidableEq F]
    [NumberField F] [Algebra K F] [AddCommGroup B]
    (W₀ : WeierstrassCurve.Affine K) [W₀.IsElliptic]
    {ι : Type} [LinearOrder ι] [Fintype ι] {d₀ d : ℕ}
    [Fintype (Col ι (PairIndex ι))] [DecidableEq (Col ι (PairIndex ι))]
    (single : Fin d₀ ≃ SingleCol ι (PairIndex ι)) (columns : Fin d ≃ Col ι (PairIndex ι))
    {A : ι → Type} [∀ i, Fintype (A i)] :
    let J := markedShort (W₀.c₄/12) (W₀.c₆/216)
    let D := J.baseChange F
    let M := W₀.baseChange F
    ∃ bad : Finset ℕ, (∀ p ∈ bad, Nat.Prime p) ∧
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ (φ : B ≃+ D.Point) (coords : killedBy N B ≃+ ZMod N × ZMod N)
      {G : Type} [AddCommGroup G] (P Q : G) (hQ : N • Q = P)
      (basis : killedBy N G ≃+ TorsionCoords ι N)
      (base : ι → G →+ B) (mark : ∀ i, A i → B)
      (proj : ∀ z : killedBy N G, ∀ i, base i z.val = (coords.symm ((basis z).1 i)).val),
    let Y := Multiplicative (Fin d₀ → ZMod N)
    let π := single.symm ∘ collapseCol ∘ columns
    ∃ exc : Finset Y, exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
    let χ := entry75ShortBaseChange W₀ F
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
      ∀ (root : ZMod N → F) (n : ℕ) (x₀ : MarkParam ι (PairIndex ι) → ℚ_[p]),
      (∀ j, ‖x₀ (.inl j)‖ ≤ ((p : ℝ)^39)⁻¹) →
      ∀ y : Y, y ∉ exc →
      let w := Multiplicative.ofAdd (y.toAdd ∘ π)
      let z := (algebraMap ℚ_[p] L) ∘ x₀
      let coordinates := psiManyCoord D M e (b₀ ∘ χ.symm) ∘ φ
      let labels := fun _ : PsiAxis ι => coords
      let point := chosenManyGeneratorPoint columns labels (fun _ => coordinates) root w
      let R := fun i : ι => chosenManyGeneratorBase labels (w.toAdd ∘ columns.symm) (.inl i)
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
  intro J D M
  obtain ⟨bad, primes, step⟩ := hp17ChosenTransport (B := B) (F := F) W₀
  refine ⟨bad, primes, ?_⟩
  filter_upwards [n7HallSubfamilyActual (K := A) single] with m hall
  intro k hk level N φ coords G instG P Q hQ basis base mark proj Y π
  obtain ⟨exc, _, loss, _, valid⟩ := hall k hk P Q hQ basis coords base mark proj columns
  refine ⟨exc, loss, ?_⟩
  intro χ e
  obtain ⟨b₀, law₀, law, disk⟩ := step φ coords
  refine ⟨b₀, law₀, law, ?_⟩
  intro L instField instChar instComplete instUltra p instPrime instAlgebra g good E g₂
  obtain ⟨W, T, hw, chart, flow, bound⟩ := disk L p g good
  refine ⟨W, T, hw, chart, flow, ?_⟩
  intro root n x₀ small y hy w z
  have hz (j) : ‖z (.inl j)‖ ≤ ((p : ℝ)^39)⁻¹ := by
    simpa only [z, Function.comp_apply, norm_algebraMap'] using small j
  exact bound ι columns root n z w hz (valid y hy).1
end Q484.Native1421
