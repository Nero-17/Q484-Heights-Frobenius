import N9ClosedCompositeCycleEvaluation

open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical ENat

theorem Q484.Local.n9FundamentalFiniteComposite
    {Z R B : Scheme.{0}} (t : Z ⟶ R) [IsClosedImmersion t]
    (j : R ⟶ B) [IsClosedImmersion j] (C : Finset B) (z : ↥C → Z)
    (hex : ∀ w : Z, closure ({w} : Set Z) ∈ irreducibleComponents Z ↔
      ∃! q : ↥C, z q = w)
    (l : B → ℕ)
    (hlen : ∀ q : ↥C, Module.length ↥(Z.presheaf.stalk (z q)) ↥(Z.presheaf.stalk (z q)) ≠ ⊤ ∧
      (l q.val : ℕ∞) = Module.length ↥(Z.presheaf.stalk (z q)) ↥(Z.presheaf.stalk (z q)))
    (D : AlgebraicCycle B ℕ) :
    let H := {w : Z // closure ({w} : Set Z) ∈ irreducibleComponents Z}
    ∀ [Fintype H],
    let dim := fun (X : Scheme.{0}) (x : X) => topologicalKrullDim ↥(closure ({x} : Set X))
    let len := fun w : Z => Module.length ↥(Z.presheaf.stalk w) ↥(Z.presheaf.stalk w)
    let fundamental : AlgebraicCycle Z ℕ := ∑ w : H, single w.val (len w.val).toNat
    AlgebraicCycle.map (t ≫ j) (dim Z) (dim B) fundamental = D →
    (∀ w : H, len w.val ≠ ⊤ ∧ ∃! q : ↥C, z q = w.val ∧ (l q.val : ℕ∞) = len w.val) ∧
    AlgebraicCycle.map j (dim R) (dim B) (AlgebraicCycle.map t (dim Z) (dim R) fundamental) = D := by
  intro H inst dim len fundamental hD
  refine ⟨?_, ((n9ClosedCompositeCycleEvaluation t j).1 fundamental).trans hD⟩
  intro w
  obtain ⟨q,hq,hu⟩ := (hex w.val).mp w.property
  have h : len (z q) ≠ ⊤ ∧ (l q.val : ℕ∞) = len (z q) := hlen q
  rw [hq] at h
  exact ⟨h.1,q,⟨hq,h.2⟩,fun y hy => hu y hy.1⟩
