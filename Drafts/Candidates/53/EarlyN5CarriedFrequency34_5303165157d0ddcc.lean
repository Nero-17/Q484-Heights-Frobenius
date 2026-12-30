import Q484Recovery093CarriedChoices
import Q484.Smooth.FourierTest

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5CarriedFrequency34 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {b s l : ℕ} {Letter : Type} (n : ℕ) (t : Fin l → Fin (b*s) × Bool)
    (digitsOf : Fin (b*s) × Bool → ℤ → List Letter)
    (encode : Bool → Letter → Ξ)
    (correction : Bool → Fin l → Matrix X X ℂ) (p : List (Fin l)) :
    let r := fun j : Fin l => ((finProdFinEquiv (m := b) (n := s)).symm (t j).1).2.val
    let terms := fun _ : Fin l => Finset.range (2*n+1)
    let word := fun (j : Fin l) (a : ℕ) =>
      digitsOf (t j) ((2 : ℤ)^(r j) * Q484.Smooth.kernelFreq n a)
    let weight := fun (j : Fin l) (a : ℕ) =>
      Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a (Q484.Smooth.cosineMass n) (t j).2
    letI := u.finΛ
    letI := u.decΛ
    let T := fun j => u.R * u.data.1 j * u.C
    ∀ b : Bool,
      (p.map (fun i => u.R * correction b i * u.C +
        ∑ l ∈ terms i, weight i l • (((word i l).map (encode b)).map T).prod)).prod =
      ∑ choice : ∀ j : Fin p.length, Option (↥(terms (p.get j))),
        (List.ofFn (fun j =>
          (choice j).elim (1 : ℂ) (fun l => weight (p.get j) l.val) •
          (choice j).elim (u.R * correction b (p.get j) * u.C)
            (fun l => (((word (p.get j) l.val).map (encode b)).map T).prod))).prod := by
  intro r terms word weight
  exact recovery093CarriedChoices u terms word encode weight correction p

end Q484.Compression.BoxInputs
