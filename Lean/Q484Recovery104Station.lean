import JV10WordDefect1802
import JV10RowsB1712
namespace Q484.Tensor
open Module
open scoped Classical
set_option maxHeartbeats 2000000

private theorem stationRangeAdd {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A B : Module.End K V) :
    finrank K (LinearMap.range (A + B)) ≤
      finrank K (LinearMap.range A) + finrank K (LinearMap.range B) := by
  have h : LinearMap.range (A + B) ≤ LinearMap.range A ⊔ LinearMap.range B := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨A x, ⟨x,rfl⟩, B x, ⟨x,rfl⟩, rfl⟩
  exact (Submodule.finrank_mono h).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)).le)

private theorem stationRangeSum {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (s : Finset I) (b : I → K)
    (A : I → Module.End K V) :
    finrank K (LinearMap.range (∑ i ∈ s, b i • A i)) ≤
      ∑ i ∈ s, finrank K (LinearMap.range (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have hz : LinearMap.range (0 : Module.End K V) ≤ (⊥ : Submodule K V) := by
      rintro _ ⟨x,rfl⟩
      exact Submodule.zero_mem _
    exact (Submodule.finrank_mono hz).trans (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h : LinearMap.range (b i • A i) ≤ LinearMap.range (A i) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨b i • x, by rw [map_smul, LinearMap.smul_apply]⟩
    exact (stationRangeAdd _ _).trans (Nat.add_le_add (Submodule.finrank_mono h) ih)

theorem recovery104Station {K E Register Shift I : Type*}
    [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (box : Submodule K E) (c d : Bool → Module.End K box)
    (s t : Register → Shift → Module.End K box)
    (terms : Finset I) (weight : I → K)
    (word : I → List (Bool ⊕ (Register × Shift)))
    (P Q : Module.End K box) :
    finrank K (LinearMap.range
      ((P + ∑ i ∈ terms, weight i • boxWord1712 box c s (word i)) -
       (Q + ∑ i ∈ terms, weight i • boxWord1712 box d t (word i)))) ≤
    finrank K (LinearMap.range (P - Q)) +
      ∑ i ∈ terms, ((word i).map (fun j => finrank K (LinearMap.range
        (Sum.elim c (fun u : Register × Shift => s u.1 u.2) j -
         Sum.elim d (fun u : Register × Shift => t u.1 u.2) j)))).sum := by
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hs : (∑ i ∈ terms, (weight i • boxWord1712 box c s (word i) -
      weight i • boxWord1712 box d t (word i))) =
      ∑ i ∈ terms, weight i • (boxWord1712 box c s (word i) -
        boxWord1712 box d t (word i)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact (smul_sub (weight i) (boxWord1712 box c s (word i))
      (boxWord1712 box d t (word i))).symm
  rw [hs]
  refine (stationRangeAdd _ _).trans (Nat.add_le_add (le_refl _) ?_)
  refine (stationRangeSum terms weight
    (fun i => boxWord1712 box c s (word i) - boxWord1712 box d t (word i))).trans ?_
  exact Finset.sum_le_sum (fun i _ => boxWordDefect1802 box c d s t (word i))
end Q484.Tensor
