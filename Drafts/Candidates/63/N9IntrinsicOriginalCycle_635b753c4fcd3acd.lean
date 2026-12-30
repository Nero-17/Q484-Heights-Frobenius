import N9IntrinsicLayerFromChartLengths
import N9ClosedImmersionCyclePushforward

open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical ENat
theorem Q484.Local.n9IntrinsicOriginalCycle
    {Z R B : Scheme.{0}} (t : Z ⟶ R) [IsClosedImmersion t]
    (j : R ⟶ B) [IsClosedImmersion j] (p : B)
    (hY : Set.range j = closure ({p} : Set B)) (cut : Set B)
    (ht : Set.range t = Set.preimage j cut)
    (C : Finset B)
    (hmem : ∀ q : B, q ∈ C ↔ ∃ D ∈ irreducibleComponents ↥(closure ({p} : Set B) ∩ cut),
      closure ({q} : Set B) = Set.image (Subtype.val : ↥(closure ({p} : Set B) ∩ cut) → B) D)
    (z : ↥C → Z) (x : ↥C → R) (hzx : ∀ q, t (z q) = x q)
    (hx : ∀ q, j (x q) = q.val)
    (l : B → ℕ) (hl : ∀ q : ↥C,
      (Module.length ↥(Z.presheaf.stalk (z q)) ↥(Z.presheaf.stalk (z q))).toNat = l q.val)
    (D : AlgebraicCycle B ℕ)
    (hD : AlgebraicCycle.map j
      (fun x : R => topologicalKrullDim ↥(closure ({x} : Set R)))
      (fun y : B => topologicalKrullDim ↥(closure ({y} : Set B)))
      (∑ q : ↥C, single (x q)
        (Module.length ↥(Z.presheaf.stalk (z q)) ↥(Z.presheaf.stalk (z q))).toNat) = D)
    (pairing : AlgebraicCycle B ℕ →+ ℤ) :
    let wZ := fun x : Z => topologicalKrullDim ↥(closure ({x} : Set Z))
    let wB := fun x : B => topologicalKrullDim ↥(closure ({x} : Set B))
    let H := {w : Z // closure ({w} : Set Z) ∈ irreducibleComponents Z}
    ∃ inst : Fintype H,
      letI := inst
      let fundamental : AlgebraicCycle Z ℕ := ∑ w : H, single w.val
        (Module.length ↥(Z.presheaf.stalk w.val) ↥(Z.presheaf.stalk w.val)).toNat
      AlgebraicCycle.map (t ≫ j) wZ wB fundamental = D ∧
        ∀ n : ℤ, pairing D = n ↔ pairing (AlgebraicCycle.map (t ≫ j) wZ wB fundamental) = n := by
  intro wZ wB H
  obtain ⟨_, _, _, inst, hmap, _⟩ :=
    Q484.Local.n9IntrinsicLayerFromChartLengths t j p hY cut ht C hmem z x hzx hx l hl pairing
  letI : Fintype H := inst
  refine ⟨inst, ?_⟩
  let weight := fun q : ↥C =>
    (Module.length ↥(Z.presheaf.stalk (z q)) ↥(Z.presheaf.stalk (z q))).toNat
  have heq : (∑ q : ↥C, single q.val (l q.val) : AlgebraicCycle B ℕ) = D := by
    refine Eq.trans ?_ (((Q484.Local.n9ClosedImmersionCyclePushforward j).2 C x weight).symm.trans hD)
    apply Finset.sum_congr rfl
    intro q _
    have hw : weight q = l q.val := hl q
    rw [hx q, hw]
  refine ⟨hmap.trans heq, ?_⟩
  intro n
  exact iff_of_eq (congrArg (fun c : AlgebraicCycle B ℕ => pairing c = n) (hmap.trans heq).symm)
