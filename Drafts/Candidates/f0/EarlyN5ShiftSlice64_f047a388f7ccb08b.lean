import EarlyN5PassiveGrid63
import Q484.Compression.LocalShift

namespace Q484.Tensor
open scoped Kronecker

theorem earlyN5ShiftSlice64 {T Y F X : Type} [Fintype T] [DecidableEq T]
    [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F] [Fintype X]
    (V : Matrix X (T × Y × F) ℂ) (A : Matrix (T × Y × F) X ℂ) (hav : A * V = 1)
    (G E W D U P : Matrix F F ℂ) (scale : ℝ) (huw : U * W = 1)
    (hphys : G - E - W * D * U = W * P * U)
    (hfrac : (P.rank : ℝ) ≤ (1 / scale^18) * (Fintype.card F : ℝ)) :
    let shift := fun M : Matrix F F ℂ =>
      Q484.Compression.registerShift T (Q484.Compression.registerShift Y M)
    let old := V * shift (G - E) * A
    let ideal := V * shift (W * D * U) * A
    old - ideal = V * shift (W * P * U) * A ∧
    ((old - ideal).rank : ℝ) ≤ (1 / scale^18) * (Fintype.card X : ℝ) ∧
    (∀ z : T × Y, let sectionAt := fun i : F => (z.1, z.2, i)
      U * (A * (old - ideal) * V).submatrix sectionAt sectionAt * W = P) ∧
    (IsEmpty (T × Y) → old = 0 ∧ ideal = 0) := by
  intro shift old ideal
  let axis := Equiv.prodAssoc T Y F
  have map_eq (M : Matrix F F ℂ) :
      ((1 : Matrix (T × Y) (T × Y) ℂ) ⊗ₖ M).reindex axis axis = shift M := by
    ext ⟨t,y,i⟩ ⟨u,z,j⟩ : 1
    change (1 : Matrix (T × Y) (T × Y) ℂ) (t,y) (u,z) * M i j =
      if t = u then (if y = z then M i j else 0) else 0
    by_cases ht : t = u <;> by_cases hy : y = z <;> simp [Matrix.one_apply, ht, hy]
  have h := earlyN5PassiveGrid63 axis V A hav G E W D U P scale hphys hfrac
  simp only [map_eq] at h
  have hd : old - ideal = V * shift (W * P * U) * A := h.1
  refine ⟨hd, h.2.2, ?_, ?_⟩
  · intro z sectionAt
    have restore : A * (old - ideal) * V = shift (W * P * U) := by
      rw [hd, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hav, Matrix.one_mul,
        Matrix.mul_assoc, hav, Matrix.mul_one]
    have slice : (shift (W * P * U)).submatrix sectionAt sectionAt = W * P * U := by
      ext i j : 1
      simp [shift, sectionAt, Matrix.submatrix_apply, Q484.Compression.registerShift]
    rw [restore, slice, ← Matrix.mul_assoc U (W * P) U, ← Matrix.mul_assoc U W,
      huw, Matrix.one_mul, Matrix.mul_assoc P U W, huw, Matrix.mul_one]
  · intro empty
    have hzero (M : Matrix F F ℂ) : shift M = 0 := by
      ext i j : 1
      exact (empty.false (i.1, i.2.1)).elim
    unfold old ideal
    simp [hzero]

end Q484.Tensor
