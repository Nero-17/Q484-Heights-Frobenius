import Q484.Smooth.SliceWord
import Q484.Smooth.KSlice
import Q484.Smooth.Expansion
import Q484.Smooth.Normalize
import Q484.Upper.FieldSlice

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Spectral
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem earlyN5FieldLoss152
    (transport : ∀ {X E Ξ : Type} [Fintype X] [DecidableEq X]
    [Fintype E] [DecidableEq E] {s n : ℕ}
    (r : Fin s → ℕ) (digits : Fin s × Bool → ℤ → List Ξ)
    (letter : Bool → Ξ → Matrix X X ℂ)
    (C : Bool → Fin s × Bool → Matrix X X ℂ)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    (z : Fin s → Bool) (loss : ℕ),
    let p := List.ofFn (fun j : Fin s => j.rev)
    let bits := fun j : Fin s => z j.rev
    let A := fun b (t : Fin s × Bool) => C b t +
      ∑ a ∈ Finset.range (2*n+1), bitWeight centeredLength n a (cosineMass n) t.2 •
        ((digits t ((2 : ℤ)^(r t.1) * kernelFreq n a)).map (letter b)).prod
    let path := fun b => (p.map (fun j => A b (j,bits j))).prod
    let station := fun b (t : Fin s × Bool) => A b (t.1.rev,t.2)
    let endpoint := fun b => Matrix.of fun i j => sliceK (station b) word out input (z,i,j)
    (path false - path true).rank ≤
      (p.map (fun j => (C false (j,bits j) - C true (j,bits j)).rank)).sum + loss →
    (∀ b, endpoint b = out * path b * input) ∧
    (endpoint false - endpoint true).rank ≤
      ((word z).map (fun t => (C false (t.1.rev,t.2) - C true (t.1.rev,t.2)).rank)).sum + loss)
    (readout : ∀ {K L X : Type} [Field K] [Fintype X] [DecidableEq X]
    {s d : ℕ} (τ : K →+* ℂ) (U : L → Matrix X X K)
    (terms : Fin s × Bool → List (K × List L)) (corr : Fin s × Bool → Matrix X X K)
    (w : (Fin s → Fin 2) → Fin s → Bool)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (A : Bool → Fin s × Bool → Matrix X X ℂ) (loss : (Fin s → Bool) → ℕ),
    let actual := fun t => station (fun l => (U l).map τ)
      ((terms t).map fun c => (τ c.1,c.2)) + (corr t).map τ
    let read := fun (B : Fin s × Bool → Matrix X X ℂ) z =>
      Matrix.of fun i j => sliceK B word (out.map τ) (input.map τ) (z,i,j)
    (∀ z, (read (A false) z - read (A true) z).rank ≤ loss z) →
    ∃ low : (Fin s → Fin 2) → Matrix (ChainEnd s d) (ChainEnd s d) ℂ,
      (∀ b, (low b).rank ≤ loss (w b)) ∧
      ∀ b i j, τ (fieldArray U terms corr (word ∘ w) out input
          ((sliceIndex s d).symm (b,i,j))) - read (A true) (w b) i j =
        low b i j + (read actual (w b) i j - read (A false) (w b) i j))
    {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]
    {s d n : ℕ} (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (terms : Fin s × Bool → List (K × List Ξ)) (corr : Fin s × Bool → Matrix X X K)
    (w : (Fin s → Fin 2) → Fin s → Bool)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (r : Fin s → ℕ) (digits : Fin s × Bool → ℤ → List Ξ)
    (E T : Ξ → Matrix X X ℂ) (C : Bool → Fin s × Bool → Matrix X X ℂ)
    (N total H U : ℕ) :
    let fee := s * ((N^total * H)/(8*U^500))
    let letter := fun b l => if b = true then T l else (Z l).map τ - E l
    let A := fun b (t : Fin s × Bool) => C b t +
      ∑ a ∈ Finset.range (2*n+1), bitWeight centeredLength n a (cosineMass n) t.2 •
        ((digits t ((2 : ℤ)^(r t.1) * kernelFreq n a)).map (letter b)).prod
    let p := List.ofFn (fun j : Fin s => j.rev)
    let path := fun (z : Fin s → Bool) b => (p.map (fun j => A b (j,z j.rev))).prod
    let S := fun b (t : Fin s × Bool) => A b (t.1.rev,t.2)
    let loss := fun z => ((word z).map (fun t =>
      (C false (t.1.rev,t.2) - C true (t.1.rev,t.2)).rank)).sum + fee
    let actual := fun t => station (fun l => (Z l).map τ)
      ((terms t).map fun c => (τ c.1,c.2)) + (corr t).map τ
    let read := fun (B : Fin s × Bool → Matrix X X ℂ) z =>
      Matrix.of fun i j => sliceK B word (out.map τ) (input.map τ) (z,i,j)
    (∀ z, (path z false - path z true).rank ≤
      (p.map (fun j => (C false (j,z j.rev) - C true (j,z j.rev)).rank)).sum + fee) →
    ∃ low : (Fin s → Fin 2) → Matrix (ChainEnd s d) (ChainEnd s d) ℂ,
      (∀ b, (low b).rank ≤ loss (w b)) ∧
      ∀ b i j, τ (fieldArray Z terms corr (word ∘ w) out input
          ((sliceIndex s d).symm (b,i,j))) - read (S true) (w b) i j =
        low b i j + (read actual (w b) i j - read (S false) (w b) i j) := by
  intro fee letter A p path S loss actual read budget
  apply readout τ Z terms corr w out input S loss
  intro z
  exact (transport (n := n) r digits letter C (out.map τ) (input.map τ) z fee (budget z)).2

end Q484.Upper
