import U8FixedOffsetTaylorFW
namespace Q484.Local
open scoped NumberField
open IsDedekindDomain MvPolynomial Q484.Smooth Q484.Arch

set_option maxHeartbeats 4000000 in
theorem n9WeightedOffsetTaylorFW : open scoped NumberField in
open IsDedekindDomain MvPolynomial Q484.Smooth Q484.Arch Q484.Local in
∀ {K V I T S : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Nonempty I] (F : V → Type)
    [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)]
    (ultra : ∀ v, ∀ x y : F v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (F v)] (H P : ℝ)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 →
      (prime v).valuation K x ≤ 1)
    (Lop original correction : ∀ v, Matrix I I (F v))
    (sample : ∀ v, Matrix I I (MvPolynomial T (F v))) (x : ∀ v, T → F v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ size)
    (hl : ∀ v i j, ‖Lop v i j‖ ≤ size)
    (E : ∀ v, Matrix I I (F v))
    (he : ∀ v, E v = Lop v - original v + (sample v).map (eval (x v)) * (1 - correction v))
    (hH : 0 ≤ H) (hsize : size ≤ (2 : ℝ) ^ H)
    (M : S → Matrix I I K) (U : Matrix I I K) (π : V → Equiv.Perm I)
    (places : V → NumberField.FinitePlace K) (base fee₀ fee₁ : NumberField.FinitePlace K → ℝ)
    (cost : ℝ) (budgetB factorialPower order : ℕ)
    (nonneg : ∀ l, 0 ≤ base l + fee₀ l + fee₁ l)
    (budget : ∀ s : Finset (NumberField.FinitePlace K),
      (∑ l ∈ s, groupRankDegree l / Module.finrank ℚ K * (base l + fee₀ l + fee₁ l)) ≤ cost)
    (reserve : ∀ v,
      cost / (groupRankDegree (places v) / Module.finrank ℚ K) + budgetB +
        factorialPower * Real.logb 2 order.factorial ≤ H ∨
      ∃ cap : ℝ, base (places v) + fee₀ (places v) + fee₁ (places v) ≤ cap ∧
        cap + budgetB + factorialPower * Real.logb 2 order.factorial ≤ H)
    (v₀ : V)
    (jointFinite : ∀ l z, (∃ v s i j,
      (Q484.Local.waveShear (π v) (M s) * Q484.Local.waveShear (π v) U) i j = z) →
      Q484.Local.groupRankAbs l z ≤ (2 : ℝ) ^ (base l + fee₀ l + fee₁ l + budgetB + factorialPower * Real.logb 2 order.factorial))
    (normCompat : ∀ v z, ‖algebraMap K (F v) z‖ ≤ Q484.Local.groupRankAbs (places v) z)
    (support : V → Finset S) (weight : ∀ v, S → F v)
    (small : ∀ v s, s ∈ support v → ‖weight v s‖ ≤ 1)
    (sample_eq : ∀ v, (sample v).map (eval (x v)) =
      ∑ s ∈ support v, weight v s • (Q484.Local.waveShear (π v) (M s)).map (algebraMap K (F v)))
    (correction_eq : ∀ v, correction v =
      (Q484.Local.waveShear (π v) U).map (algebraMap K (F v)))
    {A : Type} [DecidableEq A] {d J : ℕ} (jets : Finset (Fin d → ℕ))
    (hj : ∀ k ∈ jets, (∑ i, k i) ≤ J) (idx : I ≃ A × ↥jets)
    (av : ∀ v, A → (Fin d → ℕ) → F v)
    (b : A → (Fin d → ℕ) → (T →₀ ℕ) → MvPolynomial T K)
    (r δ m c B : ℝ) (hr : 0 ≤ r) (hz : ∀ v i, ‖x v i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-c)) (hp₀ : 0 ≤ P) (hc : 0 < c)
    (smallM : m ≤ P) (scale : 41 ≤ c * B)
    (keep : Finset (T →₀ ℕ))
    (trunc : ∀ u : T →₀ ℕ, (∑ k ∈ u.support, u k) ≤ ⌈B * P⌉₊ → u ∈ keep)
    (gauss : ∀ v i (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ u,
      ‖eval (x v) (MvPolynomial.map (algebraMap K (F v)) (b i k u))‖ *
        δ ^ (∑ l ∈ u.support, u l) ≤ (2 : ℝ) ^ m)
    (series : ∀ v i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      HasSum (fun u => eval (x v) (MvPolynomial.map (algebraMap K (F v)) (b i k u)) *
        ∏ l ∈ u.support, x v l ^ u l) (av v i k))
    (horig : ∀ v, original v = waveShear (π v) ((localGridJet jets (av v)).submatrix idx idx))
    (hsample : ∀ v, sample v = (waveShear (π v)
      ((polyGridJet jets (fun i k => ∑ u ∈ keep, b i k u * monomial u (1 : K))).submatrix idx idx)).map
        (MvPolynomial.map (algebraMap K (F v))))
    (dense : ∀ v, DenseRange (algebraMap K (F v))) (fw : fullBallApproximation K),
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let u := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ v, 0 ≤ base (places v) + fee₀ (places v) + fee₁ (places v) ∧
      base (places v) + fee₀ (places v) + fee₁ (places v) ≤
        cost / (groupRankDegree (places v) / Module.finrank ℚ K) ∧
      base (places v) + fee₀ (places v) + fee₁ (places v) + budgetB +
        factorialPower * Real.logb 2 order.factorial ≤ H) ∧
    (∀ l s i j, Q484.Local.groupRankAbs l ((M s * U) i j) ≤ (2 : ℝ) ^ (base l + fee₀ l + fee₁ l + budgetB + factorialPower * Real.logb 2 order.factorial)) ∧
    (∀ v i j, ‖original v i j‖ ≤ (2 : ℝ) ^ m) ∧
    ∃ lift : V → Matrix I I K,
      ∃ D : Ideal (𝓞 K), D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)} ∧ D ≠ ⊥ ∧ normalizedLogNorm D = (2 * (e : ℝ)) * Real.log p ∧
      (∀ v i j, IdealClears D (lift v i j)) ∧
      (∀ v i j (σ : K →+* ℂ), ‖σ (lift v i j)‖ ≤
        ((E v).rank : ℝ) * (Real.exp (ballThreshold K) * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        let shifted := sample v * (correction v).map C + ((lift v).map (algebraMap K (F v))).map C
        (∀ i j, ‖Lop v i j - eval (x v) (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
        ∀ i j, ‖eval (x v) (shifted i j)‖ ≤ size := by
  intro K V I T S field nf fi di ni F norms algebras ultra p hp normAlg H P
    prime compatible Lop original correction sample x size hs hl E he hH hsize
    M U π places base fee₀ fee₁ cost budgetB factorialPower order nonneg budget reserve
    v₀ jointFinite normCompat support weight small sample_eq correction_eq
    A decA d J jets hj idx av b r δ m c B hr hz margin ratio hp₀ hc smallM scale keep trunc
    gauss series horig hsample dense fw
  classical
  have singleton : ∀ v, base (places v) + fee₀ (places v) + fee₁ (places v) ≤
      cost / (groupRankDegree (places v) / Module.finrank ℚ K) := by
    intro v
    have hd : (0 : ℝ) < Module.finrank ℚ K := by
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
    apply (le_div_iff₀ (div_pos (groupRankDegree_pos (places v)) hd)).mpr
    rw [mul_comm]
    simpa only [Finset.sum_singleton] using budget {places v}
  have localBound : ∀ v, base (places v) + fee₀ (places v) + fee₁ (places v) +
      budgetB + factorialPower * Real.logb 2 order.factorial ≤ H := by
    intro v
    rcases reserve v with hrsv | ⟨cap, hcap, hrsv⟩
    · exact le_trans (add_le_add_left (add_le_add_left (singleton v) _) _) hrsv
    · exact le_trans (add_le_add_left (add_le_add_left hcap _) _) hrsv
  refine ⟨fun v => ⟨nonneg _, singleton v, localBound v⟩, ?_⟩
  exact u8FixedOffsetTaylorFW (K := K) F ultra p H P prime compatible Lop original
    correction sample x size hs hl E he hH hsize M U π places
    (fun l => base l + fee₀ l + fee₁ l + budgetB + factorialPower * Real.logb 2 order.factorial)
    v₀ jointFinite localBound normCompat support weight small sample_eq correction_eq
    jets hj idx av b r δ m c B hr hz margin ratio hp₀ hc smallM scale keep trunc gauss
    series horig hsample dense fw

end Q484.Local
