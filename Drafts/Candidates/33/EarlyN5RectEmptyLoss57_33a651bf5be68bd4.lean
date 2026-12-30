import EarlyN5Rect25
import Q484.Compression.Model

namespace Q484.Compression
open scoped Matrix.Norms.L2Operator

theorem earlyN5RectEmptyLoss57 {m N : ℕ} {Y F E S : Type}
    [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
    [Fintype E] [DecidableEq E]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (hda : D * A = 1) (B : ℝ) (hb : 0 ≤ B)
    (ha : ∀ i k, ‖A i k‖ ≤ B) (hd : ∀ k i, ‖D k i‖ ≤ B)
    (T : S → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) (w : List S) (c : ℂ)
    (out : Matrix E (Fin m → Fin N) ℂ) (input : Matrix (Fin m → Fin N) E ℂ) :
    let i := A.submatrix id f
    let p := D.submatrix f id
    let err := c • (i * (w.map T).prod * p - (w.map fun l => i * T l * p).prod)
    err = (if w.isEmpty then c • (i * p - 1) else 0) ∧
    ‖err‖ ≤ (if w.isEmpty then ‖c‖ * ((Fintype.card Y : ℝ) * (N : ℝ)^m * B^2 +
      ‖(1 : Matrix Y Y ℂ)‖) else 0) ∧
    out * p * err * (i * input) = 0 := by
  intro i p err
  have hp : p * i = 1 := by
    ext x y
    change (D * A) (f x) (f y) = (1 : Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) x y
    rw [hda]
    simp [Matrix.one_apply]
  have prod (v : List S) :
      p * (v.map fun l => i * T l * p).prod = (v.map T).prod * p := by
    induction v with
    | nil => simp
    | cons l v ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul,
        Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have he : err = (if w.isEmpty then c • (i * p - 1) else 0) := by
    dsimp only [err]
    cases w with
    | nil => simp
    | cons l v =>
      simp only [List.map_cons, List.prod_cons, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      rw [Matrix.mul_assoc (i * T l) p, prod]
      simp [Matrix.mul_assoc]
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    split
    · obtain ⟨hi, hp'⟩ := earlyN5Rect25 f A D B hb ha hd
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      refine (Matrix.l2_opNorm_mul i p).trans ?_
      refine (mul_le_mul hi hp' (norm_nonneg p) (by positivity)).trans ?_
      apply le_of_eq
      calc
        _ = (Real.sqrt (Fintype.card Y))^2 * (Real.sqrt ((N : ℝ)^m))^2 * B^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    · simp
  · rw [he]
    split
    · have hz : p * (i * p - 1) = 0 := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, hp, Matrix.one_mul, Matrix.mul_one, sub_self]
      rw [Matrix.mul_assoc out p, Matrix.mul_smul, hz]
      simp
    · simp

end Q484.Compression
