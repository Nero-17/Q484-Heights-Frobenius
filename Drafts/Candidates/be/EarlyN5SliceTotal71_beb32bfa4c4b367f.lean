import EarlyN5OrderedExpand25
import Q484.Smooth.SliceWord
import Q484.Smooth.KSlice
import Q484.Smooth.Kernel

namespace Q484.Smooth
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5SliceTotal71 (expand : ∀ {X E L : Type} [Fintype X] [DecidableEq X] {s n : ℕ}
          (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
          (letter : Bool → L → Matrix X X ℂ) (v : Fin s → Bool → ℕ → ℂ)
          (C : Fin s → Bool → Matrix X X ℂ)
          (out : Matrix E X ℂ) (input : Matrix X E ℂ)
          (z : Fin s → Bool) (b : Bool) (i j : E), let W := fun (a : Fin s) (t : ℕ) =>
            ((digitsOf a ((2 : ℤ)^(r a) * kernelFreq n t)).map (letter b)).prod
          let station := fun x : Fin s × Bool =>
            (∑ t ∈ Finset.range (2*n+1), v x.1 x.2 t • W x.1 t) + C x.1 x.2
          let asc := fun (choice : Fin s → Option (↥(Finset.range (2*n+1)))) (x : Fin s × Bool) =>
            (choice x.1).elim (1 : ℂ) (fun t => v x.1 x.2 t.val) •
            (choice x.1).elim (C x.1 x.2) (fun t => W x.1 t.val)
          sliceK station word out input (z,i,j) =
            ∑ choice, sliceK (asc choice) word out input (z,i,j))
    (order : ∀ {X E L : Type} [Fintype X] [DecidableEq X] {s n : ℕ}
          (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
          (letter : Bool → L → Matrix X X ℂ) (v : Fin s → Bool → ℕ → ℂ)
          (C : Fin s → Bool → Matrix X X ℂ)
          (out : Matrix E X ℂ) (input : Matrix X E ℂ)
          (z : Fin s → Bool) (choice : Fin s → Option (↥(Finset.range (2*n+1))))
          (b : Bool) (i j : E),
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
          sliceK asc word out input (z,i,j) = (out * (List.ofFn desc).prod * input) i j)
    (transport : ∀ (s n : ℕ) {M : Type} [AddCommMonoid M],
          let p := List.ofFn (fun t : Fin s => t.rev)
          let J := Option (↥(Finset.range (2*n+1)))
          ∃ e : (Fin s → J) ≃ (Fin p.length → J),
            (∀ choice t, e choice t = choice ((p.get t).rev)) ∧
            ∀ (asc : (Fin s → J) → M) (desc : (Fin p.length → J) → M),
              (∀ choice, asc choice = desc (fun t => choice ((p.get t).rev))) →
              (∑ choice, asc choice) = ∑ choice, desc choice)
    {X E L : Type} [Fintype X] [DecidableEq X] {s n : ℕ}
    (r : Fin s → ℕ) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Matrix X X ℂ) (v : Fin s → Bool → ℕ → ℂ)
    (C : Fin s → Bool → Matrix X X ℂ)
    (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    (z : Fin s → Bool) (b : Bool) (i j : E) :
    let W := fun (a : Fin s) (t : ℕ) =>
      ((digitsOf a ((2 : ℤ)^(r a) * kernelFreq n t)).map (letter b)).prod
    let station := fun x : Fin s × Bool =>
      (∑ t ∈ Finset.range (2*n+1), v x.1 x.2 t • W x.1 t) + C x.1 x.2
    let asc := fun (choice : Fin s → Option (↥(Finset.range (2*n+1)))) (x : Fin s × Bool) =>
      (choice x.1).elim (1 : ℂ) (fun t => v x.1 x.2 t.val) •
      (choice x.1).elim (C x.1 x.2) (fun t => W x.1 t.val)
    let p := List.ofFn (fun t : Fin s => t.rev)
    let term := fun (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) (t : Fin p.length) =>
      let u := (p.get t).rev
      (choice t).elim (1 : ℂ) (fun a => v u (z u) a.val) •
      (choice t).elim (C u (z u)) (fun a => W u a.val)
    sliceK station word out input (z,i,j) =
      ∑ choice, (out * (List.ofFn (term choice)).prod * input) i j := by
  classical
  intro W station asc p term
  obtain ⟨_, _, reindex⟩ := transport s n (M := ℂ)
  refine (expand (n := n) r digitsOf letter v C out input z b i j).trans ?_
  apply reindex (fun choice => sliceK (asc choice) word out input (z,i,j))
    (fun choice => (out * (List.ofFn (term choice)).prod * input) i j)
  intro choice
  exact (order (n := n) r digitsOf letter v C out input z choice b i j).2

end Q484.Smooth
