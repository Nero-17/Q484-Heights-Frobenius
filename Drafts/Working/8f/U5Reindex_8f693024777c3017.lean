import U5ActualBasis
import Q484.Smooth.GlobalPhysical
import Q484.Smooth.GlobalResidueOption

namespace Q484.Sampling
open Finset Q484.Compression Q484.Smooth Q484.Corners Q484.Stopping
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

def u5Dictionary (k L d : ℕ) :=
  univ.filter (fun f : Fin k → Option (Fin L × Fin d) => ∃ i, f i = none)

abbrev U5Proper (k L d : ℕ) :=
  ↥((fullSelectionIndices (Fin k) (Fin L × Fin d))ᶜ)

def u5Graph (k L d : ℕ) : ↥(u5Dictionary k L d) ≃ U5Proper k L d :=
  Equiv.subtypeEquiv optionSelectionEquiv (by
    intro f
    change f ∈ u5Dictionary k L d ↔ optionSelection f ∈
      (fullSelectionIndices (Fin k) (Fin L × Fin d))ᶜ
    rw [u5Dictionary, mem_filter, and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨i, hi⟩
      apply optionSelection_proper
      intro h
      obtain ⟨p,hp⟩ := h i
      rw [hi] at hp
      cases hp
    · intro h
      by_contra! hall
      apply (mem_compl.mp h)
      rw [mem_fullSelectionIndices, mem_fullSelections_iff]
      refine ⟨(mem_allSelections _).mp (optionSelection f).property, ?_⟩
      intro i
      cases hi : f i with
      | none => exact (hall i hi).elim
      | some p => exact ⟨p,(mem_optionSelection _ _ _).mpr hi⟩)

theorem u5EmptyGraph (k L d : ℕ) (hk : 2 ≤ k) :
    ((u5Graph k L d ⟨fun _ => none, (shiftU5ProperCoords k d L hk).2.2⟩).val).val = ∅ := by
  change (optionSelection (fun _ : Fin k => (none : Option (Fin L × Fin d)))).val = ∅
  ext ⟨i,b⟩
  simp

def u5ProperIndex (k L d : ℕ) : Fin (u5Dictionary k L d).card ≃ U5Proper k L d :=
  (Finset.equivFin (u5Dictionary k L d)).symm.trans (u5Graph k L d)

def u5LeftIndex (P U : Type) [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U] :
    P ≃ ↥((collapsedFull P U)ᶜ) :=
  Equiv.ofBijective (fun p => ⟨Sum.inl p, by simp [collapsedFull]⟩) (by
    constructor
    · intro a b h
      exact Sum.inl_injective (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      cases x with
      | inl p => exact ⟨p,rfl⟩
      | inr u => exact ((mem_compl.mp hx) (mem_map.mpr ⟨u,mem_univ _,rfl⟩)).elim)

def u5MoveJet {p q : ℕ} (e : Fin p ≃ Fin q) (J : ℕ) : JetIndex p J ≃ JetIndex q J :=
  Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl ℕ)) (by
    intro a
    change (∑ i, a i) < J ↔ (∑ j, a (e.symm j)) < J
    rw [e.symm.sum_comp a])

def u5Pack {A B C D E F : Type} :
    ((A × B) × (C × D)) × (E × F) ≃ (E × C) × (((F × D) × A) × B) where
  toFun x := ((x.2.1,x.1.2.1),(((x.2.2,x.1.2.2),x.1.1.1),x.1.1.2))
  invFun y := (((y.2.1.2,y.2.2),(y.1.2,y.2.1.1.2)),(y.1.1,y.2.1.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

def u5Split (I A B : Type) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p := fun i => (p.1 i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def u5Grouped (d k L N J J' m : ℕ) [NeZero N]
    (e : (Fin k → Fin d) ≃ Fin (d ^ k)) (S : AddSubgroup (Fin (d ^ k) → ZMod N)) :
    let F := collapsedFull (U5Proper k L d) (Fin k → Fin L)
    let p := (u5Dictionary k L d).card
    let G := Fin d → ZMod N
    let Y := Subtype (allowedLabels (Fin L)
      (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))
    ((Fin (k * L) → G × JetIndex d J) × ((Fin p → ZMod N) × JetIndex p J')) ×
      ((Fin k → Fin L) → ↥S × Fin m) ≃
      Y × ((RetainedBox F m J' × (Fin k × Fin L → G)) ×
          (Fin k × Fin L → JetIndex d J)) := by
  intro F p G Y
  let a := u5ProperIndex k L d
  let b := (a.trans (u5LeftIndex (U5Proper k L d) (Fin k → Fin L))).trans
    (Finset.equivFin Fᶜ)
  let c := (collapsedEquiv (U5Proper k L d) (Fin k → Fin L)).symm
  let jets := (Equiv.arrowCongr (finProdFinEquiv (m := k) (n := L)).symm
    (Equiv.refl (G × JetIndex d J))).trans (u5Split _ _ _)
  let proper := (Equiv.arrowCongr a (Equiv.refl (ZMod N))).prodCongr (u5MoveJet b J')
  let full := (u5Split (Fin k → Fin L) (↥S) (Fin m)).trans
    ((Equiv.arrowCongr c (Multiplicative.ofAdd : S ≃ Multiplicative S)).prodCongr
     (Equiv.arrowCongr c (Equiv.refl (Fin m))))
  exact (((jets.prodCongr proper).prodCongr full).trans u5Pack).trans
    ((targetGridLabels e S (Fin L)).symm.prodCongr
      (((retainedBoxEquiv F m J').symm.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)))

def u5ActualReindex (d k m : ℕ) [NeZero (m ^ k)]
    (e : (Fin k → Fin d) ≃ Fin (d ^ k)) (S : AddSubgroup (Fin (d ^ k) → ZMod (m ^ k))) :
    let X := Real.logb 2 m
    let R := (2 : ℝ) ^ (Real.logb 2 X ^ 2)
    let L := ⌈X ^ 3⌉₊
    let F := collapsedFull (U5Proper k L d) (Fin k → Fin L)
    let Y := Subtype (allowedLabels (Fin L)
      (↑(S.map (targetEquiv (m ^ k) e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod (m ^ k))))
    U5ActualState d k m S ≃ Y ×
      ((RetainedBox F m ⌈(m : ℝ) * R ^ 20⌉₊ × (Fin k × Fin L → Fin d → ZMod (m ^ k))) ×
        (Fin k × Fin L → JetIndex d ⌈(m : ℝ) * R ^ 40⌉₊)) := by
  intro X R L F Y
  exact u5Grouped d k L (m ^ k) ⌈(m : ℝ) * R ^ 40⌉₊ ⌈(m : ℝ) * R ^ 20⌉₊ m e S

#print axioms u5EmptyGraph
#print axioms u5ActualReindex
end
end Q484.Sampling
