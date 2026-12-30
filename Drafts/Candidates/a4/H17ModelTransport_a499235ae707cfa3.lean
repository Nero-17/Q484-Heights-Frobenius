import H17FiniteCoherent
import Q484.JointCrystal.Entry75ShortBaseChange
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Height Q484.HeightFull Q484.Signed.Direct Q484.JointCrystal
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true

theorem hp17ModelTransport {K F B : Type} [Field K] [CharZero K] [Field F] [DecidableEq F]
    [NumberField F] [Algebra K F] [AddCommGroup B]
    (W₀ : WeierstrassCurve.Affine K) [W₀.IsElliptic] :
    let J := markedShort (W₀.c₄/12) (W₀.c₆/216)
    let D := J.baseChange F
    let M := W₀.baseChange F
    ∃ bad : Finset ℕ, (∀ p ∈ bad, Nat.Prime p) ∧
    ∀ {N : ℕ} [NeZero N]
    (φ : B ≃+ D.Point) (coords : killedBy N B ≃+ ZMod N × ZMod N),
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
  intro J D M
  letI : J.IsElliptic := entry75ShortElliptic W₀
  letI : M.IsElliptic := ⟨by
    change IsUnit (W₀.map (algebraMap K F)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact W₀.isUnit_Δ.map _⟩
  letI : D.IsElliptic := ⟨by
    change IsUnit (J.map (algebraMap K F)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact J.isUnit_Δ.map _⟩
  have a4 : D.a₄ = -M.c₄/48 := by
    change algebraMap K F (-(W₀.c₄ / 12) / 4) = -(W₀.map (algebraMap K F)).c₄ / 48
    rw [WeierstrassCurve.map_c₄]
    simp only [map_div₀,map_neg,map_ofNat]
    ring
  have a6 : D.a₆ = -M.c₆/864 := by
    change algebraMap K F (-(W₀.c₆ / 216) / 4) = -(W₀.map (algebraMap K F)).c₆ / 864
    rw [WeierstrassCurve.map_c₆]
    simp only [map_div₀,map_neg,map_ofNat]
    ring
  obtain ⟨bad, primes, step⟩ := hp17FiniteCoherent (B := B) D M
  refine ⟨bad, primes, ?_⟩
  intro N level φ coords
  exact step (N := N) (map_zero (algebraMap K F)) (map_zero (algebraMap K F))
    (map_zero (algebraMap K F)) a4 a6 φ coords
end Q484.Native1421
