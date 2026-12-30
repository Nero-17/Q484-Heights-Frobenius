import Q484.Smooth.FullTransfer
namespace Q484.Smooth
open Q484.Compression Finset Matrix
set_option maxHeartbeats 4000000
theorem earlyN5SampleRank79 (cosine : ∀ {H m N s : ℕ} [NeZero N] {Y F I : Type}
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
    (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ) :
    let n := ⌊x^3/2⌋₊
    let u := fun (t : Fin (m*s) × Bool) a => (2 : ℤ)^(waveBit t) * kernelFreq n a
    let w := fun (t : Fin (m*s) × Bool) a => bitWeight centeredLength n a (cosineMass n) t.2
    (∀ t, ∀ a ∈ waveIndices x,
      ((distinguishedLift e (fullWaveTerm f A D t (u t a)) - E t (u t a)).rank : ℝ) ≤ ρ) →
    (∀ t : Fin (m*s) × Bool, H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m-1)) + (waveIndices x).card * ρ ≤ (r : ℝ)) →
    ∀ t : Fin (m*s) × Bool,
      (fullGridLeft e f A * Matrix.diagonal (gridValue N s m H x t) * fullGridRight e f D -
        ∑ a ∈ waveIndices x, w t a • E t (u t a)).rank ≤ r := by
  intro n u w hE hrank t
  obtain ⟨_, arc⟩ := cosine e f A D x hx t
  rw [fullWaveStation_expand] at arc
  apply (Nat.cast_le (α := ℝ)).mp
  exact (waveRank (waveIndices x) (w t) _
    (fun a => distinguishedLift e (fullWaveTerm f A D t (u t a)))
    (fun a => E t (u t a)) _ ρ arc (hE t)).trans (hrank t)
end Q484.Smooth
