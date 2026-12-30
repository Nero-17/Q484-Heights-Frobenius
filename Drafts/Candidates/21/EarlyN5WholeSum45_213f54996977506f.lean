import EarlyN5OrderedExpand25
import Q484.Smooth.FourierTest
import Q484.Smooth.Kernel

namespace Q484.Compression
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem wholeOfFn45 {E F : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype F] [DecidableEq F] (basis : Module.Basis F ℂ E)
    (l : ℕ) (v : Fin l → Module.End ℂ E) :
    LinearMap.toMatrix basis basis (List.ofFn v).prod =
      (List.ofFn (fun i => LinearMap.toMatrix basis basis (v i))).prod := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      LinearMap.toMatrix_mul, ih (fun i => v i.succ)]

theorem earlyN5WholeSum45 {E T L : Type} [AddCommGroup E] [Module ℂ E]
    [Fintype T] [DecidableEq T] {k N s n : ℕ}
    (basis : Module.Basis (T × (Fin k → Fin N)) ℂ E)
    (r : Fin s → ℕ) (z : Fin s → Bool) (digitsOf : Fin s → ℤ → List L)
    (letter : Bool → L → Module.End ℂ E) (P : Bool → Fin s → Module.End ℂ E) :
    let p := List.ofFn (fun j : Fin s => j.rev)
    let w := fun (i : Fin s) (a : ℕ) => Q484.Smooth.bitWeight Q484.Smooth.centeredLength n a
      (Q484.Smooth.cosineMass n) (z i)
    let W := fun (b : Bool) (i : Fin s) (a : ℕ) =>
      ((digitsOf i ((2 : ℤ)^(r i) * Q484.Smooth.kernelFreq n a)).map (letter b)).prod
    let A := fun (b : Bool) (i : Fin s) => P b i + ∑ a ∈ Finset.range (2*n+1), w i a • W b i a
    let whole := fun (b : Bool) (choice : Fin p.length → Option (↥(Finset.range (2*n+1)))) =>
      (List.ofFn (fun j =>
        (choice j).elim (1 : ℂ) (fun a => w (p.get j) a.val) •
        (choice j).elim (P b (p.get j)) (fun a => W b (p.get j) a.val))).prod
    ∀ b, (p.map (A b)).prod = ∑ choice, whole b choice ∧
      LinearMap.toMatrix basis basis (p.map (A b)).prod =
        ∑ choice, LinearMap.toMatrix basis basis (whole b choice) := by
  classical
  intro p w W A whole b
  have aux : (p.map (A b)).prod = ∑ choice, whole b choice := by
    apply (LinearMap.toMatrix basis basis).injective
    rw [map_sum, ← List.ofFn_getElem_eq_map p (A b), wholeOfFn45]
    have station (i : Fin s) : LinearMap.toMatrix basis basis (A b i) =
        LinearMap.toMatrix basis basis (P b i) +
          ∑ a : ↥(Finset.range (2*n+1)), w i a.val • LinearMap.toMatrix basis basis (W b i a.val) := by
      unfold A
      rw [map_add, map_sum]
      simp only [map_smul]
      exact congrArg (fun M => LinearMap.toMatrix basis basis (P b i) + M)
        (Finset.sum_coe_sort (Finset.range (2*n+1))
          (fun a => w i a • LinearMap.toMatrix basis basis (W b i a))).symm
    simp_rw [station]
    refine Eq.trans (Q484.Unnumbered20.earlyN5OrderedExpand25
      (W := fun _ : Fin p.length => ℕ) (fun _ => Finset.range (2*n+1))
      (fun j => LinearMap.toMatrix basis basis (P b (p.get j)))
      (fun j a => LinearMap.toMatrix basis basis (W b (p.get j) a))
      (fun j => w (p.get j))) ?_
    apply Finset.sum_congr rfl
    intro choice _
    unfold whole
    rw [wholeOfFn45]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    cases choice j <;> simp
  exact ⟨aux, by rw [aux, map_sum]⟩

end Q484.Compression
