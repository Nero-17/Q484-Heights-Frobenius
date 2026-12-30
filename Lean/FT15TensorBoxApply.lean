import FT15DegreeBox
import FT15TensorDen
import FT15AffineArch

namespace Q484.Quant

theorem ft15TensorBoxApply {ι S K : Type} [Fintype ι] [Field K] [CharZero K]
    (τ : K) (U : S → Matrix ι ι K) (H : ℝ) (hH : 0 ≤ H)
    (hτ : ∀ φ : K →+* ℂ, ‖φ τ‖ ≤ H)
    (hU : ∀ (φ : K →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H)
    (σ : S) (c₀ m k T : ℕ) (B : ℝ) (hc : 0 < c₀)
    (hlog : Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ))
    (integralEntry : (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι ℤ) :
    let entry : (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι K :=
      Sum.elim (fun _ => MvPolynomial.C τ) (Sum.elim
        (fun i => ∑ j, MvPolynomial.C (-U σ i j) * MvPolynomial.X j)
        (fun ij => MvPolynomial.C (U σ ij.1 ij.2)))
    (∀ j, (entry j).totalDegree ≤ 1) →
    (∀ j, MvPolynomial.map (Int.castRingHom K) (integralEntry j) =
      MvPolynomial.C (c₀ : K) * entry j) →
    ∃ d : ℕ, d = c₀ ^ k ∧ 0 < d ∧
      Real.log ((d ^ T : ℕ) : ℝ) ≤ (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ))) ∧
      ∀ word : Fin k → Unit ⊕ (ι ⊕ (ι × ι)),
        let Z := ∏ a, entry (word a)
        Z.totalDegree ≤ k ∧
        MvPolynomial.map (Int.castRingHom K) (∏ a, integralEntry (word a)) =
          MvPolynomial.C (d : K) * Z ∧
        ∀ φ : K →+* ℂ, (∑ b ∈ Z.support, ‖φ (Z.coeff b)‖) ≤
          ((k : ℝ) + 1) ^ Fintype.card ι * H ^ k := by
  intro entry hdeg hclear
  obtain ⟨d, hd, hpos, _, hcost, hword⟩ :=
    ft15TensorDen entry integralEntry c₀ m k T B hc hlog hdeg hclear
  refine ⟨d, hd, hpos, hcost, ?_⟩
  intro word Z
  refine ⟨(hword word).1, (hword word).2, ?_⟩
  exact ft15DegreeBox Z k H hH (hword word).1
    (fun φ b => ft15AffineArch τ U H hH hτ hU φ σ k word b)

end Q484.Quant
