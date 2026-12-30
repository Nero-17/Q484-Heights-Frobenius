import N9ClosedImmersionCyclePushforward

open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical ENat
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9IntrinsicParentAndZeroCycles
    {Z R B : Scheme.{0}} (t : Z ⟶ R) [IsClosedImmersion t]
    (j : R ⟶ B) [IsClosedImmersion j] (p : B) (u : R) (hu : j u = p)
    (C : Finset B) (z : ↥C → Z) (hz : ∀ q, j (t (z q)) = q.val)
    (hex : ∀ w : Z, closure ({w} : Set Z) ∈ irreducibleComponents Z ↔
      ∃! q : ↥C, z q = w)
    (l : B → ℕ) (hl : ∀ q : ↥C,
      (Module.length ↥(Z.presheaf.stalk (z q)) ↥(Z.presheaf.stalk (z q))).toNat = l q.val)
    (pairing : AlgebraicCycle B ℕ →+ ℤ) :
    let wR := fun x : R => topologicalKrullDim ↥(closure ({x} : Set R))
    let wB := fun x : B => topologicalKrullDim ↥(closure ({x} : Set B))
    let wZ := fun x : Z => topologicalKrullDim ↥(closure ({x} : Set Z))
    let D := (∑ q : ↥C, single q.val (l q.val) : AlgebraicCycle B ℕ)
    let H := {w : Z // closure ({w} : Set Z) ∈ irreducibleComponents Z}
    pairing (AlgebraicCycle.map j wR wB (single u 1)) = pairing (single p 1) ∧
    ∃ inst : Fintype H,
      letI := inst
      let fundamental : AlgebraicCycle Z ℕ := ∑ w : H, single w.val
        (Module.length ↥(Z.presheaf.stalk w.val) ↥(Z.presheaf.stalk w.val)).toNat
      AlgebraicCycle.map (t ≫ j) wZ wB fundamental = D ∧
        pairing (AlgebraicCycle.map (t ≫ j) wZ wB fundamental) = pairing D := by
  intro wR wB wZ D H
  constructor
  · have h := (Q484.Local.n9ClosedImmersionCyclePushforward j).2
      ({p} : Finset B) (fun _ => u) (fun _ => 1)
    simpa [hu, wR, wB] using congrArg pairing h
  · let e : ↥C → H := fun q => ⟨z q, (hex (z q)).mpr
      ⟨q, rfl, fun b hb => Subtype.ext ((hz b).symm.trans
        ((congrArg (fun w : Z => j (t w)) hb).trans (hz q)))⟩⟩
    have he : Function.Bijective e := by
      constructor
      · intro q r h
        have hqr : z q = z r := congrArg Subtype.val h
        exact Subtype.ext ((hz q).symm.trans
          ((congrArg (fun w : Z => j (t w)) hqr).trans (hz r)))
      · intro w
        obtain ⟨q,hq,_⟩ := (hex w.val).mp w.property
        exact ⟨q, Subtype.ext hq⟩
    let E := Equiv.ofBijective e he
    letI : Fintype H := Fintype.ofEquiv ↥C E
    refine ⟨inferInstance, ?_⟩
    let weight := fun w : H =>
      (Module.length ↥(Z.presheaf.stalk w.val) ↥(Z.presheaf.stalk w.val)).toNat
    have hmap : AlgebraicCycle.map (t ≫ j) wZ wB
        (∑ w : H, single w.val (weight w) : AlgebraicCycle Z ℕ) = D := by
      rw [← E.sum_comp (fun w : H => (single w.val (weight w) : AlgebraicCycle Z ℕ))]
      refine ((Q484.Local.n9ClosedImmersionCyclePushforward (t ≫ j)).2
        C z (fun q => weight (E q))).trans ?_
      apply Finset.sum_congr rfl
      intro q _
      change single (j (t (z q))) (weight (E q)) = single q.val (l q.val)
      have hw : weight (E q) = l q.val := hl q
      rw [hw, hz q]
    exact ⟨hmap, congrArg pairing hmap⟩
