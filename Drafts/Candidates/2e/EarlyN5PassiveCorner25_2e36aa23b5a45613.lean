import Q484.Smooth.PassiveChange
import Q484.Compression.FullColumns

namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker

theorem earlyN5PassiveCorner25 {H : ℕ} {I Y F X : Type}
    [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    (e : I ≃ Fin H × Y) (f : X ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) (hda : D * A = 1)
    (U V : Matrix (Fin H) (Fin H) ℂ) (hu : U * V = 1) (hv : V * U = 1)
    (M : Matrix I I ℂ) :
    let P := distinguishedLift e (A.submatrix id f * D.submatrix f id)
    let C := passiveChange e U
    let R := passiveChange e V
    P * P = P ∧
    C * (P * M * P) * R = P * (C * M * R) * P ∧
    C * ((1 - P) * M * (1 - P)) * R = (1 - P) * (C * M * R) * (1 - P) := by
  intro P C R
  have hs : D.submatrix f id * A.submatrix id f = 1 := by
    ext i j
    change (D * A) (f i) (f j) = _
    rw [hda]
    simp [Matrix.one_apply, f.injective.eq_iff]
  have hp : A.submatrix id f * D.submatrix f id *
      (A.submatrix id f * D.submatrix f id) = A.submatrix id f * D.submatrix f id := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.submatrix f id), hs, Matrix.one_mul]
  obtain ⟨hcr, hrc, hfix⟩ := passiveChange_spec e U V hu hv
  have hcp : C * P * R = P := hfix _
  have corner (Q : Matrix I I ℂ) (hq : C * Q * R = Q) :
      C * (Q * M * Q) * R = Q * (C * M * R) * Q := by
    have hc : C * Q = Q * C := by
      calc
        C * Q = C * Q * R * C := by rw [Matrix.mul_assoc (C * Q), show R * C = 1 from hrc, Matrix.mul_one]
        _ = Q * C := by rw [hq]
    have hr : Q * R = R * Q := by
      calc
        Q * R = R * (C * Q * R) := by rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, show R * C = 1 from hrc, Matrix.one_mul]
        _ = R * Q := by rw [hq]
    rw [← Matrix.mul_assoc C, ← Matrix.mul_assoc C, hc, Matrix.mul_assoc (Q * C * M), hr]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, corner P hcp, corner (1 - P) ?_⟩
  · unfold P distinguishedLift
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hp]
  · rw [mul_sub, mul_one, sub_mul, hcp, show C * R = 1 from hcr]

end Q484.Compression
