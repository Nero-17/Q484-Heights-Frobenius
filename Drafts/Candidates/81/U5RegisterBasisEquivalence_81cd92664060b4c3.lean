import U5ActualBasisJoin
import Q484.Corners.Homogenize
import Q484.Corners.LabelEquiv
import Q484.Compression.CollapsedEquiv
import Q484.Compression.BoxCount
import Q484.Readout.ShiftQ
import Q484.Stopping.TargetReindex

noncomputable section
namespace Q484.Sampling
open Q484.Compression Q484.Corners Q484.Smooth Q484.Readout Q484.Stopping
open scoped Classical Fin.CommRing
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

private def properOptionIndex (k L d : ℕ) :
    ↥(Finset.univ.filter (fun f : Fin k → Option (Fin L × Fin d) => ∃ i, f i = none)) ≃
    ↥((fullSelectionIndices (Fin k) (Fin L × Fin d))ᶜ) := by
  refine Equiv.subtypeEquiv optionSelectionEquiv ?_
  intro f
  rw [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    mem_fullSelectionIndices, mem_fullSelections_iff]
  change (∃ i, f i = none) ↔ ¬(validSelection (optionSelection f).val ∧
    ∀ i, ∃ b, (i,b) ∈ (optionSelection f).val)
  constructor
  · rintro ⟨i,hi⟩ ⟨_,all⟩
    obtain ⟨b,hb⟩ := all i
    simpa [hi] using (mem_optionSelection f i b).mp hb
  · intro hn
    by_contra he
    apply hn
    refine ⟨(mem_allSelections _).mp (optionSelection f).property, ?_⟩
    intro i
    cases hi : f i with
    | none => exact (he ⟨i,hi⟩).elim
    | some b => exact ⟨b,(mem_optionSelection f i b).mpr hi⟩

private def properCollapsedIndex (P U : Type) [Fintype P] [Fintype U] :
    P ≃ ↥((collapsedFull P U)ᶜ) :=
  Equiv.ofBijective (fun p => ⟨Sum.inl p, by simp [collapsedFull]⟩) (by
    constructor
    · intro x y h
      exact Sum.inl_injective (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      cases x with
      | inl p => exact ⟨p, Subtype.ext rfl⟩
      | inr u => exact (Finset.mem_compl.mp hx
          (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩)).elim)

private def properDegreeIndex {P : Type} [Fintype P] {r : ℕ} (e : P ≃ Fin r) (J : ℕ) :
    JetIndex r J ≃ {a : P → ℕ // (∑ i, a i) < J} where
  toFun x := ⟨fun i => x.val (e i), by rw [e.sum_comp x.val]; exact x.property⟩
  invFun x := ⟨fun i => x.val (e.symm i), by
    unfold jetDegree
    rw [e.symm.sum_comp x.val]
    exact x.property⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv x := by apply Subtype.ext; funext i; simp

private def mappedIndex {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (S : AddSubgroup A) :
    ↥(S.map e.toAddMonoidHom) ≃ ↥S :=
  (Equiv.ofBijective (fun x : ↥S =>
      (⟨e x.val, x.val, x.property, rfl⟩ : ↥(S.map e.toAddMonoidHom))) (by
    constructor
    · intro x y he
      exact Subtype.ext (e.injective (congrArg Subtype.val he))
    · rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩)).symm

theorem u5RegisterBasisEquivalence {n N d k L m J J' : ℕ} [NeZero N]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (e : (Fin k → Fin d) ≃ Fin (d^k))
    (S : AddSubgroup (Fin (d^k) → ZMod N)) :
    let P := Finset.univ.filter (fun f : Fin k → Option (Fin L × Fin d) => ∃ i, f i = none)
    let P₁ := ↥((fullSelectionIndices (Fin k) (Fin L × Fin d))ᶜ)
    let F := collapsedFull P₁ (Fin k → Fin L)
    let G := Multiplicative (FullGrid (Fin n) N)
    let Λ := S.map (targetEquiv N e).toAddMonoidHom
    Nonempty ((Subtype (allowedLabels (Fin L) (Λ : Set _)) ×
      ((RetainedBox F m J' × (Fin k × Fin L → G)) × (Fin k × Fin L → JetIndex d J))) ≃
      (((Fin k × Fin L) → ((Fin d → ZMod N) × {a : Fin d → ℕ // (∑ i, a i) < J})) ×
      ((↥P → ZMod N) × {a : ↥P → ℕ // (∑ i, a i) < J'}) ×
      ((Fin k → Fin L) → (↥S × Fin m)))) := by
  intro P P₁ F G Λ
  let q : G ≃ (Fin d → ZMod N) := (shiftQ h N).toEquiv.trans Multiplicative.toAdd
  let p : ↥P ≃ P₁ := properOptionIndex k L d
  let b := retainedBoxEquiv F m J'
  let a := allowedLabelEquiv (Fin L) (Λ : Set _)
  let r := properDegreeIndex ((p.trans (properCollapsedIndex P₁ (Fin k → Fin L))).trans
    (Finset.equivFin Fᶜ)) J'
  let c := collapsedEquiv P₁ (Fin k → Fin L)
  let u := mappedIndex (targetEquiv N e) S
  refine ⟨(a.prodCongr ((b.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))).trans ?_⟩
  exact {
    toFun := fun x =>
      (fun i => (q (x.2.1.2 i), x.2.2 i),
       (fun i => x.1.1 (p i), r x.2.1.1.2),
       fun i => (u (x.1.2 i), x.2.1.1.1 (c.symm i)))
    invFun := fun y =>
      ((fun i => y.2.1.1 (p.symm i), fun i => u.symm (y.2.2 i).1),
       (( (fun i => (y.2.2 (c i)).2, r.symm y.2.1.2), fun i => q.symm (y.1 i).1),
        fun i => (y.1 i).2))
    left_inv := by
      rintro ⟨⟨l,s⟩,⟨⟨f,j⟩,g⟩,t⟩
      simp
    right_inv := by
      rintro ⟨x,⟨l,j⟩,s⟩
      simp
  }
theorem u5RegisterBasisCard {n N d k L m J J' : ℕ} [NeZero N]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (e : (Fin k → Fin d) ≃ Fin (d^k))
    (S : AddSubgroup (Fin (d^k) → ZMod N)) (hm : S.index = m)
    (hk : 2 ≤ k) (hJ : 1 ≤ J) (hJ' : 1 ≤ J') :
    let P := Finset.univ.filter (fun f : Fin k → Option (Fin L × Fin d) => ∃ i, f i = none)
    let P₁ := ↥((fullSelectionIndices (Fin k) (Fin L × Fin d))ᶜ)
    let F := collapsedFull P₁ (Fin k → Fin L)
    let G := Multiplicative (FullGrid (Fin n) N)
    let Λ := S.map (targetEquiv N e).toAddMonoidHom
    Nat.card (Subtype (allowedLabels (Fin L) (Λ : Set _)) ×
      ((RetainedBox F m J' × (Fin k × Fin L → G)) × (Fin k × Fin L → JetIndex d J))) =
      ((N^d * (J-1+d).choose d)^(k*L) * N^((1+d*L)^k-(d*L)^k) *
        (J'-1+((1+d*L)^k-(d*L)^k)).choose ((1+d*L)^k-(d*L)^k)) *
        N^(d^k * L^k) := by
  intro P P₁ F G Λ
  obtain ⟨f⟩ := u5RegisterBasisEquivalence (J := J) (J' := J') (L := L) (m := m) h e S
  exact (Nat.card_congr f).trans (u5ActualBasisJoin N d k L m J J' (NeZero.pos N) hk hJ hJ' S hm).2

end Q484.Sampling
