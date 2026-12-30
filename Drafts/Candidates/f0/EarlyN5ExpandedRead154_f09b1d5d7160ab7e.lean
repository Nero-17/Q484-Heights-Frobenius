import Q484.Upper.FieldSlice
import Q484.Smooth.SliceWord

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Spectral
open scoped Classical

theorem earlyN5ExpandedRead154 {K L X Y : Type} [Field K] [Fintype X] [DecidableEq X]
    {s : ℕ} (σ : K →+* ℂ) (Z : L → Matrix X X K) (E : L → Matrix X X ℂ)
    (q : Finset ℕ) (v : Fin s × Bool → ℕ → K)
    (digits : Fin s × Bool → ℤ → List L) (u : Fin s × Bool → ℕ → ℤ)
    (C : Fin s × Bool → Matrix X X K) (out : Matrix Y X K) (input : Matrix X Y K) :
    let terms := fun t => q.toList.map fun a => (v t a, digits t (u t a))
    let letter := fun (b : Bool) l => if b then (Z l).map σ - E l else (Z l).map σ
    let rounded := fun b t => station (letter b)
      ((terms t).map fun c => (σ c.1,c.2)) + (C t).map σ
    let A := fun b t => ∑ a ∈ q, σ (v t a) • ((digits t (u t a)).map (letter b)).prod
    let correction := fun t => (C t).map σ
    (∀ b, rounded b = A b + correction) ∧
    ∀ z i j, sliceK (rounded false) word (out.map σ) (input.map σ) (z,i,j) -
      sliceK (rounded true) word (out.map σ) (input.map σ) (z,i,j) =
      sliceK (A false + correction) word (out.map σ) (input.map σ) (z,i,j) -
      sliceK (A true + correction) word (out.map σ) (input.map σ) (z,i,j) := by
  intro terms letter rounded A correction
  have both (b : Bool) : rounded b = A b + correction := by
    funext t
    simp only [rounded, station, terms, List.map_map, Function.comp_def,
      Finset.sum_map_toList, Pi.add_apply, A, correction]
  refine ⟨both, ?_⟩
  intro z i j
  rw [both false, both true]

end Q484.Upper
