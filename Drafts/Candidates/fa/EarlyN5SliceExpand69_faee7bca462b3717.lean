import EarlyN5OrderedExpand25
import Q484.Smooth.SliceWord
import Q484.Smooth.KSlice
import Q484.Smooth.Kernel

namespace Q484.Smooth
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5SliceExpand69 {X E L : Type} [Fintype X] [DecidableEq X] {s n : ℕ}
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
    sliceK station word out input (z,i,j) =
      ∑ choice, sliceK (asc choice) word out input (z,i,j) := by
  classical
  intro W station asc
  have hstation (a : Fin s) : station (a, z a) = C a (z a) +
      ∑ t : ↥(Finset.range (2*n+1)), v a (z a) t.val • W a t.val := by
    unfold station
    rw [Finset.sum_coe_sort (Finset.range (2*n+1)) (fun t => v a (z a) t • W a t), add_comm]
  have hprod : ((word z).map station).prod = ∑ choice, ((word z).map (asc choice)).prod := by
    simp only [word, ← List.ofFn_eq_map, List.map_ofFn, Function.comp_def, hstation]
    rw [Q484.Unnumbered20.earlyN5OrderedExpand25 (W := fun _ : Fin s => ℕ)
      (fun _ => Finset.range (2*n+1)) (fun a => C a (z a)) W (fun a => v a (z a))]
    refine Finset.sum_congr rfl ?_
    intro choice _
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext a
    unfold asc
    cases h : choice a <;> simp [h]
  change (out * ((word z).map station).prod * input) i j =
    ∑ choice, (out * ((word z).map (asc choice)).prod * input) i j
  rw [hprod, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]

end Q484.Smooth
