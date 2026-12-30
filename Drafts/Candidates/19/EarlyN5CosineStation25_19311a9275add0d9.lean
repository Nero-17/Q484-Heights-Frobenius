import Q484.Compression.FullStation

namespace Q484.Unnumbered20
open Q484.Smooth Q484.Compression Finset Matrix

private theorem explicitArc25 (n j N : ℕ) [NeZero N] (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    let w := fun k => bitWeight centeredLength n k (cosineMass n) b
    let u := fun k => (2 : ℤ)^j * kernelFreq n k
    let W := waveMatrix N
    let C := Matrix.diagonal (fun a : Fin N =>
      (correctedHalf centeredLength (cosineDensity n) δ b
        ((2 : ℝ)^j * (a.val / (N : ℝ))) : ℂ))
    ((W * C - (∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)) * W).rank : ℝ)
      ≤ 8 * δ * N + 4 * (2 : ℝ)^j := by
  intro w u W C
  have he (a : Fin N) :
      (∑ k ∈ range (2*n+1), w k • (cyclicShift N (u k) *ᵥ cyclicWave a)) =
        (halfConvolution centeredLength (cosineDensity n) b
          (2^j * ((a.val : ℝ) / N)) : ℂ) • cyclicWave a := by
    rw [cosineHalf_fourier, Finset.sum_smul]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [cyclicShift_mulVec, smul_smul]
    have phase : bitCharacter (u k) ((a.val : ℝ) / N) =
        bitCharacter (kernelFreq n k) (2^j * ((a.val : ℝ) / N)) := by
      unfold u bitCharacter
      congr 1
      push_cast
      ring
    rw [phase]
    <;> rfl
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun a =>
    (halfConvolution centeredLength (cosineDensity n) b
      ((2 : ℝ)^j * (a.val / (N : ℝ))) : ℂ))
  have eq : (∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)) * W = W * B := by
    rw [Finset.sum_mul]
    ext i a
    have h := congrFun (he a) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h
    simp only [Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      B, Matrix.mul_diagonal, W, waveMatrix, Matrix.of_apply]
    rw [mul_comm (cyclicWave a i)]
    simpa only [Matrix.mul_apply, W, waveMatrix, Matrix.of_apply] using h
  rw [eq, ← Matrix.mul_sub]
  have hr := rank_correctedHalf_sub centeredLength (cosineDensity n) δ b N (2^j)
    (Nat.pos_of_ne_zero (NeZero.ne N)) (by positivity) hδ
  refine (Nat.cast_le.mpr (Matrix.rank_mul_le_right W (C - B))).trans ?_
  simpa only [C, B, Nat.cast_pow, Nat.cast_ofNat] using hr

theorem earlyN5CosineStation25 {H m N s : ℕ} [NeZero N] {Y F I : Type*}
    [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (x : ℝ) (hx : 0 ≤ x) (t : Fin (m*s) × Bool) :
    let n := ⌊x^3/2⌋₊
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    let w := fun k => bitWeight centeredLength n k (cosineMass n) t.2
    let u := fun k => (2 : ℤ)^r * kernelFreq n k
    (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^r * n) ∧
    ((fullGridLeft e f A * Matrix.diagonal (gridValue N s m H x t) * fullGridRight e f D -
      distinguishedLift e (fullWaveStation f A D x t w u)).rank : ℝ) ≤
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^r) * (N:ℝ)^(m-1)) := by
  intro n r w u
  refine ⟨fun k hk => ⟨cosineBitWeight_norm n k t.2, kernelFreq_scaled_le n k r hk⟩, ?_⟩
  refine ((Nat.cast_le (α := ℝ)).mpr (full_grid_rank e f A D x t w u)).trans ?_
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let g := gridFactor N s m x t
  have hr := explicitArc25 n r N t.2 (show 0 ≤ 1/x by positivity)
  have hf : g (gridActive t) = fun z : Fin N =>
      (correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊) (1/x) t.2
        ((2 : ℝ)^r * (z.val / (N : ℝ))) : ℂ) := by
    funext z
    simp only [g,gridFactor,r,↓reduceIte]
  unfold fullTranslation
  rw [← fullShift]
  have h := full_wave_rank (gridActive t) g (gridFactor_inactive N s m x t)
    (∑ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), w k • cyclicShift N (u k))
  refine ((Nat.cast_le (α := ℝ)).mpr h).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,hf]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

end Q484.Unnumbered20
