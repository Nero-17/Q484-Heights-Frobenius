import EarlyN5Rect25
import Q484.Compression.Model
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

private theorem rectChainRaw25 {m N : ℕ} {Y F E S : Type}
    [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
    [Fintype E] [DecidableEq E]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (hda : D * A = 1) (B : ℝ) (hb : 0 ≤ B)
    (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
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
  obtain ⟨hA, hD⟩ := earlyN5Rect25 f A D B hb ha hd
  rw [← padded_chain (A.submatrix id f) (D.submatrix f id) hp T w out input,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left hD (norm_nonneg _))) (norm_nonneg _)
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

theorem earlyN5RectChain25 {m N : ℕ} {Y F E S : Type}
    [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
    [Fintype E] [DecidableEq E]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (hda : D * A = 1) (B : ℝ) (hb : 0 ≤ B)
    (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (T : S → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) (w : List S)
    (out : Matrix E (Fin m → Fin N) ℂ) (input : Matrix (Fin m → Fin N) E ℂ)
    (M correction : Matrix Y Y ℂ) :
    ‖out * D.submatrix f id * (M + correction) * (A.submatrix id f * input) -
      out * (w.map T).prod * input‖ ≤
      ‖out‖ * ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2) *
      ‖M + correction - (w.map fun a => A.submatrix id f * T a * D.submatrix f id).prod‖ *
      ‖input‖ ∧
    out * D.submatrix f id * (1 : Matrix Y Y ℂ) * (A.submatrix id f * input) = out * input := by
  constructor
  · refine (rectChainRaw25 f A D hda B hb ha hd T w out input M correction).trans ?_
    apply le_of_eq
    have pair : (Real.sqrt ((N : ℝ)^m) * (Real.sqrt (Fintype.card Y) * B)) *
        (Real.sqrt (Fintype.card Y) * (Real.sqrt ((N : ℝ)^m) * B)) =
        (Fintype.card Y : ℝ) * (N : ℝ)^m * B^2 := by
      calc
        _ = (Real.sqrt (Fintype.card Y))^2 * (Real.sqrt ((N : ℝ)^m))^2 * B^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [← pair]
    ring
  · have hp : D.submatrix f id * A.submatrix id f = 1 := by
      ext i j
      change (D * A) (f i) (f j) = (1 : Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) i j
      rw [hda]
      simp [Matrix.one_apply]
    rw [Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (D.submatrix f id), hp,
      Matrix.one_mul]

end Q484.Compression
