import Q484.Upper.FieldSlice
import Q484.Smooth.SliceWord

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Spectral
open scoped Classical
set_option maxHeartbeats 4000000

theorem earlyN5GridResidual153 {K L X Y : Type} [Field K] [Fintype X] [DecidableEq X]
    {s d : ℕ} (σ : K →+* ℂ) (Z : L → Matrix X X K) (E : L → Matrix X X ℂ)
    (terms : Fin s × Bool → List (K × List L)) (corr : Fin s × Bool → Matrix X X K)
    (w : (Fin s → Fin 2) → Fin s → Bool) (g : ChainEnd s d → Y)
    (out : Matrix Y X K) (input : Matrix X Y K)
    (exactStation : Fin s × Bool → Matrix X X ℂ) :
    let rounded := fun (b : Bool) t => station
      (fun l => if b then (Z l).map σ - E l else (Z l).map σ)
      ((terms t).map fun c => (σ c.1,c.2)) + (corr t).map σ
    let reversed := fun t : Fin s × Bool => exactStation (t.1.rev,t.2)
    let read := fun (A : Fin s × Bool → Matrix X X ℂ) b i j =>
      sliceK A word (out.map σ) (input.map σ) (w b,g i,g j)
    (∀ A b i j, sliceK A word ((out.submatrix g id).map σ)
      ((input.submatrix id g).map σ) (w b,i,j) = read A b i j) ∧
    ∀ b i j, σ (fieldArray Z terms corr (word ∘ w) (out.submatrix g id)
        (input.submatrix id g) ((sliceIndex s d).symm (b,i,j))) - read reversed b i j =
      (read (rounded false) b i j - read (rounded true) b i j) +
      (read (rounded true) b i j - read reversed b i j) := by
  intro rounded reversed read
  have transport (A : Fin s × Bool → Matrix X X ℂ) (b : Fin s → Fin 2) (i j : ChainEnd s d) :
      sliceK A word ((out.submatrix g id).map σ) ((input.submatrix id g).map σ)
        (w b,i,j) = read A b i j := by
    simp only [read, sliceK, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
  refine ⟨transport, ?_⟩
  intro b i j
  rw [fieldArray_map]
  change sliceK (rounded false) word ((out.submatrix g id).map σ)
    ((input.submatrix id g).map σ) (w b,i,j) - read reversed b i j = _
  rw [transport]
  abel

end Q484.Upper
