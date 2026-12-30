import Q484.Compression.FullStationDefs

namespace Q484.Compression
open Q484.Smooth

theorem earlyN5PathTable25 {m N s : ℕ} [NeZero N] {Y F : Type*}
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (x : ℝ) (t : Fin (m*s) × Bool) (w : ℕ → ℂ) (u : ℕ → ℤ)
    (correction : Matrix Y Y ℂ) :
    let words := Finset.range (2*⌊x^3/2⌋₊+1)
    let shift := fun k : ℕ => tensorCyclicShift N (Pi.single (gridActive t) (u k))
    fullTranslation N x t w u = (∑ k : ↥words, w k.val • shift k.val) ∧
    correction + fullWaveStation f A D x t w u =
      ∑ j : Option (↥words), j.elim correction (fun k =>
        w k.val • (A.submatrix id f * shift k.val * D.submatrix f id)) := by
  classical
  intro words shift
  have h : fullTranslation N x t w u = ∑ k : ↥words, w k.val • shift k.val := by
    exact (Finset.sum_attach words (fun k => w k • shift k)).symm
  refine ⟨h, ?_⟩
  rw [Fintype.sum_option, fullWaveStation, h, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Option.elim_none, Option.elim_some, Matrix.mul_smul, Matrix.smul_mul]

end Q484.Compression
