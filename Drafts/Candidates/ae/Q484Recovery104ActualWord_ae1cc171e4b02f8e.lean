import Q484Recovery104ImageProjection

namespace Q484.Tensor

theorem recovery104ActualWord {Z I J W U K : Type} [Field K]
    [Fintype I] [DecidableEq I] [Fintype J]
    (correction : Z → Matrix I I ℂ)
    (basis : ∀ z, Module.Basis J ℂ (LinearMap.range (correction z).mulVecLin))
    (orth : ∀ z, Orthonormal ℂ (fun j =>
      (WithLp.toLp 2 ((basis z j).val) : EuclideanSpace ℂ I)))
    (σ : K →+* ℂ) (bits : ℕ) (s : Z → Finset W) (w : Z → W → ℂ)
    (v : Z → W → K) (A : Z → Matrix I J K) (B : Z → Matrix J I K)
    (bound : ℝ) :
    let L := fun z => Matrix.of (fun x j => (basis z j).val x)
    let R := fun z => (L z).conjTranspose * correction z
    let e := 2 / (2 : ℝ)^bits
    (∀ z k, ‖w z k - σ (v z k)‖ ≤ e) →
    (∀ z (letters : W → List U) (T : U → Matrix I I K) (E : W → Matrix I I K) i j,
        ‖weightedWords (s z) (w z) (L z * R z) letters
          (fun u => (T u).map σ) (fun k => (E k).map σ) i j -
          σ (weightedWords (s z) (v z) (A z * B z) letters T E i j)‖ ≤
          Fintype.card J * (1 * e + e * ((Fintype.card I : ℝ) * bound + e)) +
          ∑ k ∈ s z, e * ‖(((letters k).map (fun u => (T u).map σ)).prod *
            (E k).map σ) i j‖) →
    ∀ z (word : W → List U) (T : U → Matrix I I ℂ) i j,
      ‖(correction z + ∑ k ∈ s z, w z k • ((word k).map T).prod) i j -
        ((A z * B z).map σ + ∑ k ∈ s z, σ (v z k) • ((word k).map T).prod) i j‖ ≤
        Fintype.card J * (1 * e + e * ((Fintype.card I : ℝ) * bound + e)) +
        ∑ k ∈ s z, e * ‖((word k).map T).prod i j‖ := by
  intro L R e hw hWord z word T i j
  have restore : L z * R z = correction z :=
    recovery104ImageProjection correction basis orth z
  have hc : ‖correction z i j - σ ((A z * B z) i j)‖ ≤
      Fintype.card J * (1 * e + e * ((Fintype.card I : ℝ) * bound + e)) := by
    have h := hWord z (fun _ => []) (fun _ => 0) (fun _ => 0) i j
    rw [restore] at h
    simpa [weightedWords, Matrix.map_apply] using h
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add hc
    ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
  intro k _
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hw z k) (norm_nonneg _)

end Q484.Tensor
