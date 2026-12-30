import EarlyN5SampleRank79
namespace Q484.Smooth
open Q484.Compression Finset Matrix
set_option maxHeartbeats 4000000
theorem earlyN5PhysicalRank83 (cosine : ∀ {H m N s : ℕ} [NeZero N] {Y F I : Type}
    [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (x : ℝ) (hx : 0 ≤ x) (t : Fin (m*s) × Bool),
    let n := ⌊x^3/2⌋₊
    let r := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.val
    let w := fun k => bitWeight centeredLength n k (cosineMass n) t.2
    let u := fun k => (2 : ℤ)^r * kernelFreq n k
    (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^r * n) ∧
    ((fullGridLeft e f A * Matrix.diagonal (gridValue N s m H x t) * fullGridRight e f D -
      distinguishedLift e (fullWaveStation f A D x t w u)).rank : ℝ) ≤
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^r) * (N:ℝ)^(m-1)))
    {H m N s r : ℕ} [NeZero N] {Y F I : Type} [Fintype I] [Fintype Y] [Fintype F] [DecidableEq F]
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (x ρ : ℝ) (hx : 0 ≤ x)
    (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    {B : ℝ} {M : ℕ} (hda : D * A = 1)
    (ha : ∀ i j, ‖A i j‖ ≤ B) (hd : ∀ i j, ‖D i j‖ ≤ B)
    (hM : (N : ℝ)^m * B ≤ 2^M)
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ)
    (hbudget : H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(s-1)) * (N : ℝ)^(m-1)) +
      (waveIndices x).card * ρ ≤ (r : ℝ)) :
    let L := fullGridLeft e f A
    let R := fullGridRight e f D
    let n := ⌊x^3/2⌋₊
    let u := fun (t : Fin (m*s) × Bool) a => (2 : ℤ)^(waveBit t) * kernelFreq n a
    let w := fun (t : Fin (m*s) × Bool) a => bitWeight centeredLength n a (cosineMass n) t.2
    R * L = 1 ∧ (∀ i j, ‖L i j‖ ≤ 2^M) ∧ (∀ i j, ‖R i j‖ ≤ 2^M) ∧
    ∀ t : Fin (m*s) × Bool,
      (L * Matrix.diagonal (gridValue N s m H x t) * R -
        ∑ a ∈ waveIndices x, w t a • E t (u t a)).rank ≤ r := by
  intro L R n u w
  obtain ⟨h,hl,hr⟩ := full_grid_basis e f A D hda ha hd
  refine ⟨h, fun i j => (hl i j).trans hM, fun i j => (hr i j).trans hM, ?_⟩
  refine earlyN5SampleRank79 cosine (s := s) (r := r) e f A D x ρ hx E
    (fun t a ha' => hE t _ (kernelFreq_scaled_le n a (waveBit t) ha')) ?_
  intro t
  have hbit : waveBit t < s := ((finProdFinEquiv (m := m) (n := s)).symm t.1).2.isLt
  have hpow : (2 : ℝ)^(waveBit t) ≤ 2^(s-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans ?_ hbudget
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4))) (by positivity))
    (by positivity)) le_rfl
end Q484.Smooth
