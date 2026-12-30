import Q484.Compression.Model
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5RectLift25 {m N : ℕ} {Y F E S : Type}
    [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
    [Fintype E] [DecidableEq E]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (hda : D * A = 1) (B : ℝ) (hb : 0 ≤ B)
    (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (rect : 0 ≤ B → (∀ i k, ‖A i k‖ ≤ B) → (∀ k i, ‖D k i‖ ≤ B) →
      ‖A.submatrix id f‖ ≤ Real.sqrt (Fintype.card Y) * (Real.sqrt ((N : ℝ)^m) * B) ∧
      ‖D.submatrix f id‖ ≤ Real.sqrt ((N : ℝ)^m) * (Real.sqrt (Fintype.card Y) * B))
    (T : S → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) (w : List S)
    (out : Matrix E (Fin m → Fin N) ℂ) (input : Matrix (Fin m → Fin N) E ℂ)
    (M correction : Matrix Y Y ℂ) :
    ‖out * D.submatrix f id * (M + correction) * (A.submatrix id f * input) -
      out * (w.map T).prod * input‖ ≤
      (‖out‖ * (Real.sqrt ((N : ℝ)^m) * (Real.sqrt (Fintype.card Y) * B))) *
      ‖M + correction - (w.map fun a => A.submatrix id f * T a * D.submatrix f id).prod‖ *
      ((Real.sqrt (Fintype.card Y) * (Real.sqrt ((N : ℝ)^m) * B)) * ‖input‖) := by
  have hp : D.submatrix f id * A.submatrix id f = 1 := by
    ext i j
    have h := congrArg (fun Z : Matrix F F ℂ => Z (f i) (f j)) hda
    simpa [Matrix.mul_apply, Matrix.one_apply, f.injective.eq_iff] using h
  obtain ⟨hA, hD⟩ := rect hb ha hd
  rw [← padded_chain (A.submatrix id f) (D.submatrix f id) hp T w out input,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left hD (norm_nonneg _))) (norm_nonneg _)
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

end Q484.Compression
