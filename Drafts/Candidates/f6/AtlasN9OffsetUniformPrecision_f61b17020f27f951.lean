import Q484.Local.BoundedReplacement
import Q484.Local.WaveShear
import Q484.Local.GroupRankNormalized
namespace Q484.Local
open scoped NumberField
open IsDedekindDomain MvPolynomial Q484.Smooth

set_option maxHeartbeats 3500000 in
theorem atlasN9OffsetUniformPrecision : open scoped NumberField in
open IsDedekindDomain MvPolynomial Q484.Smooth in
∀ {K V I T S : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Nonempty I] (F : V → Type)
    [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)]
    (ultra : ∀ v, ∀ x y : F v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (F v)] (H P disc : ℝ)
    (w : V → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 →
      (prime v).valuation K x ≤ 1)
    (Lop original correction : ∀ v, Matrix I I (F v))
    (sample : ∀ v, Matrix I I (MvPolynomial T (F v))) (x : ∀ v, T → F v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ size)
    (hl : ∀ v i j, ‖Lop v i j‖ ≤ size)
    (ht : ∀ v i j, ‖(original v - (sample v).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P))
    (E : ∀ v, Matrix I I (F v))
    (he : ∀ v, E v = Lop v - original v + (sample v).map (eval (x v)) * (1 - correction v))
    (hH : 0 ≤ H) (hsize : size ≤ (2 : ℝ) ^ H)
    (M : S → Matrix I I K) (U : Matrix I I K) (π : V → Equiv.Perm I)
    (places : V → NumberField.FinitePlace K) (bound : NumberField.FinitePlace K → ℝ)
    (coeff : ∀ l s i j, Q484.Local.groupRankAbs l ((M s * U) i j) ≤ (2 : ℝ) ^ bound l)
    (localBound : ∀ v, bound (places v) ≤ H)
    (normCompat : ∀ v z, ‖algebraMap K (F v) z‖ ≤ Q484.Local.groupRankAbs (places v) z)
    (support : V → Finset S) (weight : ∀ v, S → F v)
    (small : ∀ v s, s ∈ support v → ‖weight v s‖ ≤ 1)
    (sample_eq : ∀ v, (sample v).map (eval (x v)) =
      ∑ s ∈ support v, weight v s • (Q484.Local.waveShear (π v) (M s)).map (algebraMap K (F v)))
    (correction_eq : ∀ v, correction v =
      (Q484.Local.waveShear (π v) U).map (algebraMap K (F v))),
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let u := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, (∀ l : HeightOneSpectrum (NumberField.RingOfIntegers K),
        l ≠ prime v → l.valuation K x ≤ 1) ∧
        ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R) →
    ∃ lift : V → Matrix I I K,
      ∃ D : Ideal (𝓞 K), D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)} ∧ D ≠ ⊥ ∧ normalizedLogNorm D = (2 * (e : ℝ)) * Real.log p ∧
      (∀ v i j, IdealClears D (lift v i j)) ∧
      (∀ v i j (σ : K →+* ℂ), ‖σ (lift v i j)‖ ≤
        ((E v).rank : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        let shifted := sample v * (correction v).map C + ((lift v).map (algebraMap K (F v))).map C
        (∀ i j, ‖Lop v i j - eval (x v) (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
        ∀ i j, ‖eval (x v) (shifted i j)‖ ≤ size := by
  intro K V I T S field nf fi di ni F norms algebras ultra p hp normAlg H P disc w hw
    prime compatible Lop original correction sample x size hs hl ht E he hH hsize
    M U π places bound coeff localBound normCompat support weight small sample_eq correction_eq
  refine bounded_polynomial_replacement_principal (K := K) F ultra p H P disc w hw prime
    compatible Lop original correction sample x size hs hl ht E he hH hsize ?_
  intro v i j
  rw [sample_eq v, correction_eq v]
  classical
  have aux : ∀ t : Finset S, (∀ s ∈ t, ‖weight v s‖ ≤ 1) → ∀ l k,
      ‖((∑ s ∈ t, weight v s • (waveShear (π v) (M s)).map (algebraMap K (F v))) *
        (waveShear (π v) U).map (algebraMap K (F v))) l k‖ ≤ (2 : ℝ) ^ H := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ l k
      simp only [Finset.sum_empty, zero_mul, Matrix.zero_apply, norm_zero]
      positivity
    | @insert s t hst ih =>
      intro hwgt l k
      have hm : (waveShear (π v) (M s)).map (algebraMap K (F v)) *
          (waveShear (π v) U).map (algebraMap K (F v)) =
          (waveShear (π v) (M s * U)).map (algebraMap K (F v)) := by
        rw [← waveShear_mul]
        ext a b
        simp [Matrix.mul_apply, map_sum]
      rw [Finset.sum_insert hst, add_mul, Matrix.smul_mul, hm, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine (ultra v _ _).trans (max_le ?_ (ih (fun u hu => hwgt u (by simp [hu])) l k))
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hwgt s (Finset.mem_insert_self _ _))).trans ?_
      exact (normCompat v _).trans ((coeff (places v) s (π v l) (π v k)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (localBound v)))
  exact aux (support v) (small v) i j

end Q484.Local
