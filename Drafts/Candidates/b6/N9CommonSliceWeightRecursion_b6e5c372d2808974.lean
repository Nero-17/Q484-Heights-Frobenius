import Mathlib
import N9ParentSliceGenericCover
import N9InitialGenericWeight
import N9AllParentWeightRecursion
import N9PrefixLocalContributions

set_option maxHeartbeats 1500000 in
theorem Q484.Local.n9CommonSliceWeightRecursion :
open TopologicalSpace in
∀ {Y H : Type} [TopologicalSpace Y] [T0Space Y] [QuasiSober Y]
    [TopologicalSpace.NoetherianSpace Y] [DecidableEq Y]
    (W : Set Y) (hw : IsClosed W) (hi : IsIrreducible W)
    (fs : List H) (cut : H → Set Y) (hc : ∀ k : Fin fs.length, IsClosed (cut (fs.get k))),
    let η := hi.genericPoint
    closure ({η} : Set Y) = W ∧
    ∃ (C : ℕ → Y → Finset Y) (P : ℕ → Finset Y),
      P 0 = {η} ∧
      (∀ i, fs.length ≤ i → ∀ p, C i p = ∅) ∧
      (∀ i, P (i+1) = (P i).biUnion (C i)) ∧
      (∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p) ∧
      (∀ i, ∀ h : i < fs.length, ∀ p,
        let T := closure ({p} : Set Y) ∩ cut (fs.get ⟨i,h⟩)
        (∀ q : Y, q ∈ C i p ↔ ∃ D ∈ irreducibleComponents ↥T,
          closure ({q} : Set Y) = (Subtype.val : ↥T → Y) '' D) ∧
        ∀ y : Y, y ∈ T ↔ ∃ q ∈ C i p, y ∈ closure ({q} : Set Y)) ∧
      ∀ (l : ℕ → Y → Y → ℕ),
        (∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q) →
        ∃ m : ℕ → Y → ℕ,
          m 0 = (fun q => if q = η then 1 else 0) ∧ m 0 η = 1 ∧
          (∀ i ≤ fs.length, ∀ q, q ∈ P i ↔ 0 < m i q) ∧
          (∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q) ∧
          (∀ i, ∀ h : i < fs.length, ∀ p ∈ P i, ∀ y,
            y ∈ closure ({p} : Set Y) ∩ cut (fs.get ⟨i,h⟩) ↔
              ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set Y)) ∧
          (∀ i < fs.length, ∀ q, q ∉ P (i+1) → m (i+1) q = 0) := by
  intro Y H _ _ _ _ _ W hw hi fs cut hc
  classical
  have init := Q484.Local.n9InitialGenericWeight W hw hi
  refine ⟨init.1, ?_⟩
  have hex := fun (k : Fin fs.length) (p : Y) =>
    Q484.Local.n9ParentSliceGenericCover fs cut k p (hc k)
  let C : ℕ → Y → Finset Y := fun i p =>
    if h : i < fs.length then (hex ⟨i,h⟩ p).choose else ∅
  let P : ℕ → Finset Y := Nat.rec {hi.genericPoint} (fun i S => S.biUnion (C i))
  have hchildren : ∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p := by
    intro i _ q
    change q ∈ (P i).biUnion (C i) ↔ _
    exact Finset.mem_biUnion
  refine ⟨C, P, rfl, ?_, fun _ => rfl, hchildren, ?_, ?_⟩
  · intro i hi' p
    exact dif_neg (Nat.not_lt.mpr hi')
  · intro i h p
    simp only [C, dif_pos h]
    exact (hex ⟨i,h⟩ p).choose_spec
  · intro l hlocal
    obtain ⟨m, hm0, hinit, _, hon, hoff⟩ :=
      Q484.Local.n9AllParentWeightRecursion fs P C l
        (fun q => if q = hi.genericPoint then 1 else 0) init.2.2.1 hchildren hlocal
    have result := Q484.Local.n9PrefixLocalContributions fs cut P m l C hinit hchildren
      hlocal (fun i h p _ => by
        simp only [C, dif_pos h]
        exact (hex ⟨i,h⟩ p).choose_spec.2) hon hoff
    exact ⟨m, hm0, by rw [hm0]; simp, result.1, result.2.1, result.2.2.1, hoff⟩
