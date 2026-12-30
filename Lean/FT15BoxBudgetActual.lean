import FT15ClearedBox
import FT15BoxLogCost
import FT15BoxOverhead

namespace Q484.Quant

theorem ft15BoxBudgetActual {ι S K X : Type} [Fintype ι] [Field K] [CharZero K]
    (τ : K) (U : S → Matrix ι ι K) (H : ℝ) (hH : 0 ≤ H)
    (hτ : ∀ φ : K →+* ℂ, ‖φ τ‖ ≤ H)
    (hU : ∀ (φ : K →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H)
    (σ : S) (c₀ m k T : ℕ) (B : ℝ) (hc : 0 < c₀)
    (hlog : Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ))
    (L : List X) (t q L₁ N C : ℕ) (P A overhead loss : ℝ)
    (hm : 2 ≤ m) (hbound : H ≤ (m : ℝ) ^ C) (hA : 1 ≤ A)
    (hbudget : (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ)) +
      ((Fintype.card ι : ℝ) * Real.log ((k : ℝ) + 1) + (k : ℝ) * ((C : ℝ) * Real.log (m : ℝ)))) ≤
        overhead * Real.log 2)
    (hf : (q : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T ≤
      (loss - overhead) * Real.log 2)
    (hp : loss + (L.length + (t : ℝ) * (L.length + 1)) * (Real.log A / Real.log 2) ≤ 29 * P)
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
        ∀ φ : K →+* ℂ,
          Real.exp ((q : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T) *
            (∑ b ∈ Z.support, ‖φ ((MvPolynomial.C (d : K) * Z).coeff b)‖) ^ T ≤
            (2 : ℝ) ^ loss ∧
          A ^ L.length * (A ^ (L.length + 1)) ^ t ≤ (2 : ℝ) ^ (29 * P - loss) := by
  intro entry hdeg hclear
  obtain ⟨d, hd, hpos, hlogT, hw⟩ :=
    ft15ClearedBox τ U H hH hτ hU σ c₀ m k T B hc hlog integralEntry hdeg hclear
  have hcost := ft15BoxLogCost c₀ d m (Fintype.card ι) k T C H B overhead hc hd
    (by omega) hH hbound hlog hbudget
  refine ⟨d, hd, hpos, hlogT, ?_⟩
  intro word Z
  refine ⟨(hw word).1, (hw word).2.1, ?_⟩
  intro φ
  exact ft15BoxOverhead L t q k L₁ N T d P A overhead loss H Z φ hA
    ((hw word).2.2 φ) hcost hf hp

end Q484.Quant
