import FT15RingLift
import FT15RingCost
import FT15DegreeBox
import FT15AffineArch
import FT15BoxLogCost
import FT15BoxOverhead
import FT15LogEnvelope

namespace Q484.Quant
open scoped NumberField

theorem ft15RingBoxUniform :
∀ {ι S K X : Type} [Fintype ι] [Fintype S] [Field K] [NumberField K]
    (τ : K) (U : S → Matrix ι ι K) (extra : Finset K),
    let entry : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι K :=
      fun σ => Sum.elim (fun _ => MvPolynomial.C τ) (Sum.elim
        (fun i => ∑ j, MvPolynomial.C (-U σ i j) * MvPolynomial.X j)
        (fun ij => MvPolynomial.C (U σ ij.1 ij.2)))
    ∃ (c₀ : ℕ) (integralEntry : S → (Unit ⊕ (ι ⊕ (ι × ι))) → MvPolynomial ι (𝓞 K)),
    0 < c₀ ∧ (∀ x ∈ extra, IsIntegral ℤ ((c₀ : K) * x)) ∧
    ∀ (H : ℝ) (m k T : ℕ) (B : ℝ) (L : List X) (t q L₁ N C : ℕ) (P A overhead loss : ℝ),
    0 ≤ H → (∀ φ : K →+* ℂ, ‖φ τ‖ ≤ H) →
    (∀ (φ : K →+* ℂ) σ i, (∑ j, ‖φ (U σ i j)‖) ≤ H) →
    2 ≤ m → H ≤ (m : ℝ) ^ C → 1 ≤ A →
    Real.log (c₀ : ℝ) ≤ B * Real.log (m : ℝ) →
    (T : ℝ) * k * (B + Fintype.card ι + C) * Real.log (m : ℝ) ≤ overhead * Real.log 2 →
    (q : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T ≤ (loss - overhead) * Real.log 2 →
    loss + (L.length + (t : ℝ) * (L.length + 1)) * (Real.log A / Real.log 2) ≤ 29 * P →
    ∃ d : ℕ, d = c₀ ^ k ∧ 0 < d ∧
      Real.log ((d ^ T : ℕ) : ℝ) ≤ (T : ℝ) * ((k : ℝ) * (B * Real.log (m : ℝ))) ∧
      ∀ (σ : S) (word : Fin k → Unit ⊕ (ι ⊕ (ι × ι))),
        let Z := ∏ a, entry σ (word a)
        Z.totalDegree ≤ k ∧
        MvPolynomial.map (algebraMap (𝓞 K) K) (∏ a, integralEntry σ (word a)) =
          MvPolynomial.C (d : K) * Z ∧
        ∀ φ : K →+* ℂ,
          Real.exp ((q : ℝ) * k * L₁ * Real.log N + (T : ℝ) * Real.log T) *
            (∑ b ∈ Z.support, ‖φ ((MvPolynomial.C (d : K) * Z).coeff b)‖) ^ T ≤
            (2 : ℝ) ^ loss ∧
          A ^ L.length * (A ^ (L.length + 1)) ^ t ≤ (2 : ℝ) ^ (29 * P - loss) := by
  intro ι S K X _ _ _ _ τ U extra entry
  obtain ⟨c₀, hc, hextra, _, _, integralEntry, hentry⟩ := ft15RingLift τ U extra
  refine ⟨c₀, integralEntry, hc, hextra, ?_⟩
  intro H m k T B L t q L₁ N C P A overhead loss hH hτ hU hm hbound hA hlog hscale hf hp
  obtain ⟨d, hd, hpos, _, hlogT, hw⟩ :=
    ft15RingCost entry integralEntry c₀ m k T B hc hlog
      (fun σ => (hentry σ).1) (fun σ => (hentry σ).2.1)
  have hcost := ft15BoxLogCost c₀ d m (Fintype.card ι) k T C H B overhead hc hd
    (by omega) hH hbound hlog (ft15LogEnvelope m (Fintype.card ι) k T C B overhead hm hscale)
  refine ⟨d, hd, hpos, hlogT, ?_⟩
  intro σ word Z
  refine ⟨(hw σ word).1, (hw σ word).2, ?_⟩
  intro φ
  have hsum := ft15DegreeBox Z k H hH (hw σ word).1
    (fun ψ b => ft15AffineArch τ U H hH hτ hU ψ σ k word b) φ
  refine ft15BoxOverhead L t q k L₁ N T d P A overhead loss H Z φ hA ?_ hcost hf hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [MvPolynomial.coeff_C_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]

end Q484.Quant
