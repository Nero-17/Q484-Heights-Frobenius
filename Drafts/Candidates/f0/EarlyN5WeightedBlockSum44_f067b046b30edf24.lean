import Q484.Smooth.FourierTest
import Q484.Smooth.Kernel

namespace Q484.Compression
set_option maxHeartbeats 6000000

theorem earlyN5WeightedBlockSum44 {m N s n : ℕ} {T Y F L : Type}
    [Fintype T] [DecidableEq T]
    (f : (Fin m → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (U : Matrix (T × (Fin m → Fin N)) (Fin m → Fin N) ℂ)
    (V : Matrix (Fin m → Fin N) (T × (Fin m → Fin N)) ℂ)
    (G : Bool → Matrix (T × (Fin m → Fin N)) (T × (Fin m → Fin N)) ℂ)
    (r : Fin s → ℕ) (z : Fin s → Bool) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ)
    (correction : Bool → Fin s → Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let paths := fun (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (correction b (p.get j)) (fun a =>
          ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n a.val)).map
            (letter b)).prod))).prod
    ∀ whole : Bool → (Fin p.length → Option (↥(Finset.range (2*n+1)))) →
        Matrix (T × (Fin m → Fin N)) (T × (Fin m → Fin N)) ℂ,
      (∀ b, G b = ∑ choice, whole b choice) →
      (∀ b choice, V * whole b choice * U = paths b choice) →
      (∀ b, V * G b * U = ∑ choice, paths b choice) ∧
      (∀ b, A.submatrix id f * (V * G b * U) * D.submatrix f id =
        A.submatrix id f * (∑ choice, paths b choice) * D.submatrix f id) ∧
      A.submatrix id f * (V * G false * U) * D.submatrix f id -
        A.submatrix id f * (V * G true * U) * D.submatrix f id =
        ∑ choice, (A.submatrix id f * paths false choice * D.submatrix f id -
          A.submatrix id f * paths true choice * D.submatrix f id) := by
  intro p paths whole htotal hpath
  have compress (b : Bool) : V * G b * U = ∑ choice, paths b choice := by
    rw [htotal b, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun choice _ => hpath b choice)
  refine ⟨compress, ?_, ?_⟩
  · intro b
    rw [compress b]
  · rw [compress false, compress true, Matrix.mul_sum, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.sum_mul, Finset.sum_sub_distrib]

end Q484.Compression
