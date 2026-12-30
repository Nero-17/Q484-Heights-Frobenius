import Mathlib
import JMapSevenN9ZeroDimensionalCosets
import N9TerminalSingletonClosed
import N9IndependentTupleGrid

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local in
open scoped CategoryTheory.MonObj Classical in
theorem Q484.Local.n9ActualTuplePrefixBound :
∀ {K L H : Type} [Field K] [NumberField K] [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (W : Set (fwBase A s k)) («η» : fwBase A s k)
    (hη : closure ({«η»} : Set (fwBase A s k)) = W)
    (d : fwBase A s k → ℕ) (a N : ℕ) (hN : 0 < N)
    (b : Fin k → (Over.mk s ⟶ A.variety)) (fs : List H) (cut : H → Set (fwBase A s k))
    (Z : Set (fwBase A s k)) (S T : Finset (Fin k → (Over.mk s ⟶ A.variety)))
    (hlen : fs.length ≤ a) (hc : IsClosed Z) (hd : topologicalKrullDim Z ≤ 0)
    (hZ : Z = fs.foldl (fun Y f => Y ∩ cut f) W)
    (hkeep : ∀ x : Fin k → (Over.mk s ⟶ A.variety), (∀ i, (x i)^N = (b i)^N) → (fwEval A s k x ∈ Z ↔ fwEval A s k x ∈ W))
    (hS : ∀ x, x ∈ S ↔ fwEval A s k x ∈ Z)
    (hT : T = S.filter (fun x => ∀ i, (x i)^N = (b i)^N))
    (P : ℕ → Finset (fwBase A s k)) (m : ℕ → fwBase A s k → ℕ)
    (l : ℕ → fwBase A s k → fwBase A s k → ℕ)
    (hP : P 0 = {«η»}) (hm0 : m 0 «η» = 1)
    (hm : ∀ i ≤ fs.length, ∀ p, p ∈ P i ↔ 0 < m i p)
    (hrec : ∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
    (hcut : ∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i, ∀ y,
      y ∈ closure ({p} : Set (fwBase A s k)) ∩ cut (fs.get ⟨i, hi⟩) ↔
        ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set (fwBase A s k)))
    (hpoint : ∀ p ∈ P fs.length, d p = 1)
    (hstep : ∀ i < fs.length, ∀ p ∈ P i,
      (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p),
    (∀ x, x ∈ T ↔ fwEval A s k x ∈ W ∧ ∀ i, (x i)^N = (b i)^N) ∧
    T.card ≤ d «η» * N^(2*a) := by
  intro K L H _ _ _ _ _ A s k W «η» hη d a N hN b fs cut Z S T hlen hc hd hZ hkeep hS hT P m l hP hm0 hm hrec hcut hpoint hstep
  have hinj : Function.Injective (fwEval A s k) := by
    intro u v huv
    apply (fwProductEquiv A s k).symm.injective
    apply (fwPointEquiv A s k).injective
    exact Q484.Curve.stoll_support_injective (n9FWActualAbelian A s k).variety huv
  letI : IsLocallyNoetherian (fwBase A s k) :=
    LocallyOfFiniteType.isLocallyNoetherian (n9FWActualAbelian A s k).variety.hom
  let V := fun i : ℕ => (fs.take i).foldl (fun Y f => Y ∩ cut f) W
  have hv : ∀ i, ∀ hi : i < fs.length, V (i+1) = V i ∩ cut (fs.get ⟨i, hi⟩) := by
    intro i hi
    unfold V
    rw [List.take_succ_eq_append_getElem hi, List.foldl_append] <;> rfl
  refine n9IndependentTupleGrid (fwEval A s k) fs a N hlen hN W Z «η» cut V P m l d S T
    (fun x => ∀ i, (x i)^N = (b i)^N) hinj rfl ?_ hc hv ?_ hm hrec hcut
    (n9TerminalSingletonClosed (X := fwBase A s k) Z hc hd) hS ?_ hkeep ?_ hpoint hstep
  · unfold V
    rw [List.take_length]
    exact hZ.symm
  · intro y
    simp only [hP, Finset.mem_singleton, exists_eq_left, hη]
  · intro x
    rw [hT, Finset.mem_filter]
  · rw [hP, Finset.sum_singleton, hm0, one_mul]
