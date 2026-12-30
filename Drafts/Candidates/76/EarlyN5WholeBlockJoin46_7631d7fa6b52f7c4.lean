import EarlyN5BlockPathSum45
import EarlyN5WholeSum45

namespace Q484.Compression
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5WholeBlockJoin46 {E T Y F L : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype T] [DecidableEq T] {k N s n : ℕ}
    (basis : Module.Basis (T × (Fin k → Fin N)) ℂ E)
    (f : (Fin k → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (U : Matrix (T × (Fin k → Fin N)) (Fin k → Fin N) ℂ)
    (V : Matrix (Fin k → Fin N) (T × (Fin k → Fin N)) ℂ)
    (hVU : V * U = 1)
    (r : Fin s → ℕ) (z : Fin s → Bool) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Module.End ℂ E) (P : Bool → Fin s → Module.End ℂ E)
    (blockLetter : Bool → L → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (blockCorrection : Bool → Fin s → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (hl : ∀ b a, LinearMap.toMatrix basis basis (letter b a) * U = U * blockLetter b a)
    (hp : ∀ b i, LinearMap.toMatrix basis basis (P b i) * U = U * blockCorrection b i) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let w := fun (i : Fin s) (a : ℕ) => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a
      (Q484.Smooth.cosineMass n) (z i)
    let W := fun (b : Bool) (i : Fin s) (a : ℕ) =>
      ((digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)).map (letter b)).prod
    let station := fun (b : Bool) (i : Fin s) => P b i + ∑ a ∈ Finset.range (2*n+1), w i a • W b i a
    let G := fun b => LinearMap.toMatrix basis basis (p.map (station b)).prod
    let paths := fun (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
          (Q484.Smooth.cosineMass n) (z (p.get j))) •
        (choice j).elim (blockCorrection b (p.get j)) (fun a =>
          ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n a.val)).map
            (blockLetter b)).prod))).prod
    (∀ b, V * G b * U = ∑ choice, paths b choice) ∧
      (∀ b, A.submatrix id f * (V * G b * U) * D.submatrix f id =
        A.submatrix id f * (∑ choice, paths b choice) * D.submatrix f id) ∧
      A.submatrix id f * (V * G false * U) * D.submatrix f id -
        A.submatrix id f * (V * G true * U) * D.submatrix f id =
        ∑ choice, (A.submatrix id f * paths false choice * D.submatrix f id -
          A.submatrix id f * paths true choice * D.submatrix f id) := by
  intro p w W station G paths
  exact earlyN5BlockPathSum45 (n := n) basis f A D U V hVU G r z digitsOf
    letter P blockLetter blockCorrection hl hp
    (fun b => (earlyN5WholeSum45 (n := n) basis r z digitsOf letter P b).2)

end Q484.Compression
