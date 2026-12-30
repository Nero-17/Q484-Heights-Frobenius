import Q484.Smooth.FourierTest
import Q484.Smooth.Kernel

namespace Q484.Compression
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem blockList44 {E F G L : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    (basis : Module.Basis F ℂ E) (U : Matrix F G ℂ)
    (large : L → Module.End ℂ E) (small : L → Matrix G G ℂ)
    (h : ∀ a, LinearMap.toMatrix basis basis (large a) * U = U * small a)
    (v : List L) :
    LinearMap.toMatrix basis basis (v.map large).prod * U = U * (v.map small).prod := by
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.map_cons, List.prod_cons, LinearMap.toMatrix_mul]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h a, Matrix.mul_assoc]

private theorem blockOfFn44 {E F G : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    (basis : Module.Basis F ℂ E) (U : Matrix F G ℂ)
    (l : ℕ) (large : Fin l → Module.End ℂ E) (small : Fin l → Matrix G G ℂ)
    (h : ∀ a, LinearMap.toMatrix basis basis (large a) * U = U * small a) :
    LinearMap.toMatrix basis basis (List.ofFn large).prod * U = U * (List.ofFn small).prod := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := small), List.prod_cons, List.prod_cons,
      LinearMap.toMatrix_mul, Matrix.mul_assoc,
      ih (fun j => large j.succ) (fun j => small j.succ) (fun j => h j.succ),
      ← Matrix.mul_assoc, h 0, Matrix.mul_assoc]

theorem earlyN5BlockPath44 {E T L : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype T] [DecidableEq T] {k N s n : ℕ}
    (basis : Module.Basis (T × (Fin k → Fin N)) ℂ E)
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
    ∀ (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))),
    let whole := (List.ofFn (fun j =>
      (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
        (Q484.Smooth.cosineMass n) (z (p.get j))) •
      (choice j).elim (P b (p.get j)) (fun a =>
        ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n a.val)).map
          (letter b)).prod))).prod
    let small := (List.ofFn (fun j =>
      (choice j).elim (1 : ℂ) (fun a => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a.val
        (Q484.Smooth.cosineMass n) (z (p.get j))) •
      (choice j).elim (blockCorrection b (p.get j)) (fun a =>
        ((digitsOf (p.get j) ((2 : ℤ)^(r (p.get j)) * Q484.Smooth.kernelFreq n a.val)).map
          (blockLetter b)).prod))).prod
    LinearMap.toMatrix basis basis whole * U = U * small ∧
      V * LinearMap.toMatrix basis basis whole * U = small := by
  intro p b choice whole small
  have path : LinearMap.toMatrix basis basis whole * U = U * small := by
    unfold whole small
    apply blockOfFn44
    intro j
    rw [map_smul, Matrix.smul_mul, Matrix.mul_smul]
    cases choice j with
    | none => simp only [Option.elim_none, hp b (p.get j)]
    | some a =>
      simp only [Option.elim_some, blockList44 basis U (letter b) (blockLetter b) (hl b)]
  refine ⟨path, ?_⟩
  rw [Matrix.mul_assoc, path, ← Matrix.mul_assoc, hVU, Matrix.one_mul]

end Q484.Compression
