import FT15TensorBoxApply

namespace Q484.Quant

theorem ft15ClearedBox {ι S K : Type} [Fintype ι] [Field K] [CharZero K]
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
        ∀ φ : K →+* ℂ, (∑ b ∈ Z.support, ‖φ ((MvPolynomial.C (d : K) * Z).coeff b)‖) ≤
          (d : ℝ) * (((k : ℝ) + 1) ^ Fintype.card ι * H ^ k) := by
  intro entry hdeg hclear
  obtain ⟨d, hd, hpos, hcost, hword⟩ :=
    ft15TensorBoxApply τ U H hH hτ hU σ c₀ m k T B hc hlog integralEntry hdeg hclear
  refine ⟨d, hd, hpos, hcost, ?_⟩
  intro word Z
  refine ⟨(hword word).1, (hword word).2.1, ?_⟩
  intro φ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hword word).2.2 φ) (Nat.cast_nonneg d))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [MvPolynomial.coeff_C_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]

end Q484.Quant
