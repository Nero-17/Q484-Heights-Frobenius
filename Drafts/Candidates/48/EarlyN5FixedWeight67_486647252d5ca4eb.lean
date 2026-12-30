import EarlyN5CoordinateLoss47

namespace Q484.Compression

theorem earlyN5FixedWeight67 {K X Y : Type} [Field K] (σ : K →+* ℂ)
    (s n bits M : ℕ) (hbits : 1 ≤ bits)
    (v : Fin s × Bool → ℕ → K)
    (output : Matrix Y X K) (input : Matrix X Y K)
    (ho : ∀ i j, ‖σ (output i j)‖ ≤ (2 : ℝ)^M + 2 / (2 : ℝ)^bits)
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ (2 : ℝ)^M + 2 / (2 : ℝ)^bits) :
    let weight := fun (i : Fin s) (b : Bool) (t : ℕ) => σ (v (i,b) t)
    let bounded := ∀ i b t, t ∈ Finset.range (2*n+1) → ‖weight i b t‖ ≤ 2
    ((∀ i b t, t ∈ Finset.range (2*n+1) →
      ‖weight i b t - Q484.Smooth.bitWeight Q484.Smooth.centeredLength n t
        (Q484.Smooth.cosineMass n) b‖ ≤ 2 / (2 : ℝ)^bits) → bounded) ∧
    ((∀ q t (τ : K →+* ℂ), ‖τ (v q t)‖ ≤ 1 + 2 / (2 : ℝ)^bits) → bounded) ∧
    (∀ i j, ‖(output.map σ) i j‖ ≤ (2 : ℝ)^(M+1)) ∧
    (∀ i j, ‖(input.map σ) i j‖ ≤ (2 : ℝ)^(M+1)) := by
  intro weight bounded
  have hpow : (2 : ℝ) ≤ 2^bits := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hbits
  have hround : 2 / (2 : ℝ)^bits ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < 2^bits)).mpr hpow
  have hend : (2 : ℝ)^M + 2 / (2 : ℝ)^bits ≤ 2^(M+1) := by
    rw [pow_succ]
    have hM : (1 : ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨?_, ?_, fun i j => (ho i j).trans hend, fun i j => (hi i j).trans hend⟩
  · intro hr i b t ht
    have htri := norm_add_le (weight i b t - Q484.Smooth.bitWeight
      Q484.Smooth.centeredLength n t (Q484.Smooth.cosineMass n) b)
      (Q484.Smooth.bitWeight Q484.Smooth.centeredLength n t (Q484.Smooth.cosineMass n) b)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add ((hr i b t ht).trans hround)
      (Q484.Smooth.cosineBitWeight_norm n t b)).trans (by norm_num))
  · intro hv i b t _
    exact (hv (i,b) t σ).trans (by linarith)

end Q484.Compression
