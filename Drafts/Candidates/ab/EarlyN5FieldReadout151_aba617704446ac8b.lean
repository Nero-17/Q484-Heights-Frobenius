import Q484.Upper.FieldSlice
import Q484.Smooth.SliceWord

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Spectral
open scoped Classical

theorem earlyN5FieldReadout151 {K L X : Type} [Field K] [Fintype X] [DecidableEq X]
    {s d : ℕ} (τ : K →+* ℂ) (U : L → Matrix X X K)
    (terms : Fin s × Bool → List (K × List L)) (corr : Fin s × Bool → Matrix X X K)
    (w : (Fin s → Fin 2) → Fin s → Bool)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (A : Bool → Fin s × Bool → Matrix X X ℂ) (loss : (Fin s → Bool) → ℕ) :
    let actual := fun t => station (fun l => (U l).map τ)
      ((terms t).map fun c => (τ c.1,c.2)) + (corr t).map τ
    let read := fun (B : Fin s × Bool → Matrix X X ℂ) z =>
      Matrix.of fun i j => sliceK B word (out.map τ) (input.map τ) (z,i,j)
    (∀ z, (read (A false) z - read (A true) z).rank ≤ loss z) →
    ∃ low : (Fin s → Fin 2) → Matrix (ChainEnd s d) (ChainEnd s d) ℂ,
      (∀ b, (low b).rank ≤ loss (w b)) ∧
      ∀ b i j, τ (fieldArray U terms corr (word ∘ w) out input
          ((sliceIndex s d).symm (b,i,j))) - read (A true) (w b) i j =
        low b i j + (read actual (w b) i j - read (A false) (w b) i j) := by
  intro actual read budget
  refine ⟨fun b => read (A false) (w b) - read (A true) (w b), fun b => budget (w b), ?_⟩
  intro b i j
  rw [fieldArray_map]
  change read actual (w b) i j - read (A true) (w b) i j =
    (read (A false) (w b) i j - read (A true) (w b) i j) +
      (read actual (w b) i j - read (A false) (w b) i j)
  abel

end Q484.Upper
