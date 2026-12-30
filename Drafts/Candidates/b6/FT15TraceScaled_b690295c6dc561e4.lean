import FT15TraceWeight

namespace Q484.Tensor

theorem ft15TraceScaled :
    ∀ {F J V L : Type} [Field F] [NumberField F] [Fintype J]
      (a : NumberField.RingOfIntegers F) (t : ℕ) (places : Finset V)
      (lift : V → L → F) (T : V → L → J → F)
      (y : V → L → (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J)
      (δ : V → L → (F →ₐ[ℚ] ℂ) → ℝ) (model : V → L → EuclideanSpace ℂ J) (err : ℝ),
      (∀ v ∈ places, ∀ i, ∀ σ : F →ₐ[ℚ] ℂ,
        ‖(WithLp.toLp 2 (fun j => σ (algebraMap (NumberField.RingOfIntegers F) F a) ^ t *
          σ (T v i j)) : EuclideanSpace ℂ J) - y v i σ‖ ≤ δ v i σ) →
      (∀ v ∈ places, ∀ i, model v i = ∑ σ : F →ₐ[ℚ] ℂ, σ (lift v i) • y v i σ) →
      (∀ v ∈ places, ∀ i, (∑ σ : F →ₐ[ℚ] ℂ, ‖σ (lift v i)‖ * δ v i σ) ≤ err) →
      ∀ v ∈ places, ∀ i, ‖Q484.Criterion.rawVector (lift v i)
        ((algebraMap (NumberField.RingOfIntegers F) F a)^t • T v i) - model v i‖ ≤ err := by
  intro F J V L hf nf fj a t places lift T y δ model err he hm hb v hv i
  refine ft15TraceSample (lift v i) _ (y v i) (δ v i) _ _ ?_ (hm v hv i) (hb v hv i)
  intro σ
  simpa only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow] using he v hv i σ

theorem ft15TraceScaledArray :
    ∀ {F J L : Type} [Field F] [NumberField F] [Fintype L]
      (a : NumberField.RingOfIntegers F) (t : ℕ)
      (places : Finset (Ideal (NumberField.RingOfIntegers F))) (ξ : F) (A : J → F)
      (lift : Ideal (NumberField.RingOfIntegers F) → L → F)
      (T : Ideal (NumberField.RingOfIntegers F) → L → J → F) (X : J → F),
      (∀ j, X j = (algebraMap (NumberField.RingOfIntegers F) F a)^t *
        (ξ * A j - ∑ v ∈ places, ∑ i, lift v i * T v i j)) →
      X = Q484.Criterion.rawTraceArray places (fun _ => Finset.univ) ξ
        ((algebraMap (NumberField.RingOfIntegers F) F a)^t • A) lift
        (fun v i => (algebraMap (NumberField.RingOfIntegers F) F a)^t • T v i) := by
  intro F J L hf nf fl a t places ξ A lift T X h
  funext j
  rw [h j]
  simp only [Q484.Criterion.rawTraceArray, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro i _
    ring

end Q484.Tensor
