import Mathlib
import N9CommonSliceWeightRecursion
import N9ActualTuplePrefixBound

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local in
open scoped CategoryTheory.MonObj Classical in
theorem Q484.Local.n9CommonSliceTupleBound :
∀ {K L H : Type} [Field K] [NumberField K] [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
    (W : Set (fwBase A s k)) (hw : IsClosed W) (hi : IsIrreducible W)
    (d : fwBase A s k → ℕ) (a N : ℕ) (hN : 0 < N)
    (b : Fin k → (Over.mk s ⟶ A.variety)) (fs : List H) (cut : H → Set (fwBase A s k))
    (Z : Set (fwBase A s k)) (S T : Finset (Fin k → (Over.mk s ⟶ A.variety)))
    (hlen : fs.length ≤ a) (hc : IsClosed Z) (hd : topologicalKrullDim Z ≤ 0)
    (hZ : Z = fs.foldl (fun Y f => Y ∩ cut f) W)
    (hkeep : ∀ x : Fin k → (Over.mk s ⟶ A.variety), (∀ i, (x i)^N = (b i)^N) → (fwEval A s k x ∈ Z ↔ fwEval A s k x ∈ W))
    (hS : ∀ x, x ∈ S ↔ fwEval A s k x ∈ Z)
    (hT : T = S.filter (fun x => ∀ i, (x i)^N = (b i)^N))
    (hclosed : ∀ r : Fin fs.length, IsClosed (cut (fs.get r))),
    let «η» := hi.genericPoint
    closure ({«η»} : Set (fwBase A s k)) = W ∧
    ∃ (C : ℕ → (fwBase A s k) → Finset (fwBase A s k)) (P : ℕ → Finset (fwBase A s k)),
      P 0 = {«η»} ∧
      (∀ i, fs.length ≤ i → ∀ p, C i p = ∅) ∧
      (∀ i, P (i+1) = (P i).biUnion (C i)) ∧
      (∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p) ∧
      (∀ i, ∀ h : i < fs.length, ∀ p,
        let T := closure ({p} : Set (fwBase A s k)) ∩ cut (fs.get ⟨i,h⟩)
        (∀ q : (fwBase A s k), q ∈ C i p ↔ ∃ D ∈ irreducibleComponents ↥T,
          closure ({q} : Set (fwBase A s k)) = (Subtype.val : ↥T → (fwBase A s k)) '' D) ∧
        ∀ y : (fwBase A s k), y ∈ T ↔ ∃ q ∈ C i p, y ∈ closure ({q} : Set (fwBase A s k))) ∧
      ∀ (l : ℕ → (fwBase A s k) → (fwBase A s k) → ℕ),
        (∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q) →
        ∃ m : ℕ → (fwBase A s k) → ℕ,
          m 0 = (fun q => if q = «η» then 1 else 0) ∧ m 0 «η» = 1 ∧
          (∀ i ≤ fs.length, ∀ q, q ∈ P i ↔ 0 < m i q) ∧
          (∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q) ∧
          (∀ i, ∀ h : i < fs.length, ∀ p ∈ P i, ∀ y,
            y ∈ closure ({p} : Set (fwBase A s k)) ∩ cut (fs.get ⟨i,h⟩) ↔
              ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set (fwBase A s k))) ∧
          (∀ i < fs.length, ∀ q, q ∉ P (i+1) → m (i+1) q = 0) ∧
          (
    (∀ p ∈ P fs.length, d p = 1) →
    (∀ i < fs.length, ∀ p ∈ P i,
      (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p) →
    (∀ x, x ∈ T ↔ fwEval A s k x ∈ W ∧ ∀ i, (x i)^N = (b i)^N) ∧
    T.card ≤ d «η» * N^(2*a)) := by
  intro K L H _ _ _ _ _ A s k W hw hi d a N hN b fs cut Z S T hlen hc hd hZ hkeep hS hT hclosed
  letI : IsLocallyNoetherian (fwBase A s k) :=
    LocallyOfFiniteType.isLocallyNoetherian (n9FWActualAbelian A s k).variety.hom
  letI : CompactSpace (fwBase A s k) :=
    QuasiCompact.compactSpace_of_compactSpace (n9FWActualAbelian A s k).variety.hom
  letI : AlgebraicGeometry.IsNoetherian (fwBase A s k) :=
    AlgebraicGeometry.IsNoetherian.mk
  obtain ⟨hgen, C, P, hP, hout, hbi, hchildren, hgeom, weights⟩ :=
    n9CommonSliceWeightRecursion W hw hi fs cut hclosed
  refine ⟨hgen, C, P, hP, hout, hbi, hchildren, hgeom, ?_⟩
  intro l hlocal
  obtain ⟨m, hzero, hm0, hm, hrec, hcut, hoff⟩ := weights l hlocal
  refine ⟨m, hzero, hm0, hm, hrec, hcut, hoff, ?_⟩
  intro hpoint hstep
  exact n9ActualTuplePrefixBound A s k W hi.genericPoint hgen d a N hN b fs cut Z S T
    hlen hc hd hZ hkeep hS hT P m l hP hm0 hm hrec hcut hpoint hstep
