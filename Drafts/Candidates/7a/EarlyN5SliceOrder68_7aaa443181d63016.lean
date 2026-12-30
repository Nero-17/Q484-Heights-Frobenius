import Q484.Smooth.SliceWord
import Q484.Smooth.KSlice
import Q484.Smooth.Kernel

namespace Q484.Smooth

theorem earlyN5SliceOrder68 {X E L : Type} [Fintype X] [DecidableEq X] {s n : ℕ}
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix X X ℂ) (v : Fin s → Bool → ℕ → ℂ)
    (C : Fin s → Bool → Matrix X X ℂ)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    (z : Fin s → Bool) (choice : Fin s → Option (↥(Finset.range (2*n+1))))
    (b : Bool) (i j : E) :
    let factor := fun (a : ℕ) (digits : ℤ → List L) (weight : Bool → ℕ → ℂ)
        (correction : Bool → Matrix X X ℂ) (bit : Bool)
        (c : Option (↥(Finset.range (2*n+1)))) =>
      c.elim (1 : ℂ) (fun t => weight bit t.val) •
      c.elim (correction bit) (fun t =>
        ((digits ((2 : ℤ)^a * kernelFreq n t.val)).map (letter b)).prod)
    let asc := fun x : Fin s × Bool =>
      factor (r x.1) (digitsOf x.1) (v x.1) (C x.1) x.2 (choice x.1)
    let p := List.ofFn (fun t : Fin s => t.rev)
    let desc := fun t : Fin p.length =>
      let u := (p.get t).rev
      factor (r u) (digitsOf u) (v u) (C u) (z u) (choice u)
    (word z).map asc = List.ofFn desc ∧
    sliceK asc word out input (z,i,j) = (out * (List.ofFn desc).prod * input) i j := by
  intro factor asc p desc
  have hp : p.length = s := by simp [p]
  have same : (word z).map asc = List.ofFn desc := by
    rw [List.ofFn_congr hp desc, word, List.map_map, ← List.ofFn_eq_map]
    apply congrArg List.ofFn
    funext t
    simp [Function.comp_def, asc, desc, p, List.get_eq_getElem]
  refine ⟨same, ?_⟩
  change (out * ((word z).map asc).prod * input) i j = _
  rw [same]

end Q484.Smooth
