import H17FiniteBad
import H17SlopeCoherent
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Height Q484.HeightFull Q484.Signed.Direct
set_option maxHeartbeats 3000000

theorem hp17FiniteCoherent {F B : Type} [Field F] [DecidableEq F] [NumberField F] [AddCommGroup B]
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
  obtain ⟨bad, primes, outside⟩ := hp17FiniteBad M 1 Nat.one_pos
  refine ⟨bad, primes, ?_⟩
  intro N level a1 a2 a3 a4 a6 φ coords χ e
  obtain ⟨b₀, law₀, law, disk⟩ := hp17SlopeCoherent D M a1 a2 a3 a4 a6 φ coords
  refine ⟨b₀, law₀, law, ?_⟩
  intro L instField instChar instComplete instUltra p instPrime instAlgebra g good
  have atModel : p ∉ bad := fun h => good (Finset.mem_union.mpr (.inl h))
  have cop : ¬ p ∣ N := fun h => good (Finset.mem_union.mpr (.inr
    (Nat.mem_primeFactors.mpr ⟨instPrime.out, h, NeZero.ne N⟩)))
  obtain ⟨h1, h2, h3, h4, h6⟩ := (outside p atModel).2 L g
  exact disk L p g cop h1 h2 h3 h4 h6
end Q484.Native1421
