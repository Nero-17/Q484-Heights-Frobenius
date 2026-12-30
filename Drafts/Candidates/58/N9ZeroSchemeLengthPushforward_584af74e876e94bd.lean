import Mathlib
import N9ClosedImmersionCyclePushforward
import N9ZeroSchemeStalkOrder

open CategoryTheory AlgebraicGeometry Q484.Local Function.locallyFinsuppWithin
open scoped Classical ENat

theorem Q484.Local.n9ZeroSchemeLengthPushforward
    {Z R B : Scheme.{0}} (i : Z ⟶ R) [IsClosedImmersion i]
    (j : R ⟶ B) [IsClosedImmersion j] (C : Finset B)
    (z : ↥C → Z) (x : ↥C → R) (hx : ∀ q, i (z q) = x q)
    (g : ∀ q : ↥C, ↥(R.presheaf.stalk (x q)))
    (hker : ∀ q : ↥C, RingHom.ker (i.stalkMap (z q)).hom =
      Ideal.span ({(hx q).symm ▸ g q} : Set ↥(R.presheaf.stalk (i (z q)))))
    (l : B → ℕ) (hl : ∀ q : ↥C, l q.val =
      (Ring.ord ↥(R.presheaf.stalk (x q)) (g q)).toNat)
    (hpos : ∀ q : ↥C, 0 < l q.val)
    (D : AlgebraicCycle B ℕ)
    (hD : D = ∑ q : ↥C, single (j (x q))
      (Ring.ord ↥(R.presheaf.stalk (x q)) (g q)).toNat) :
    let len := fun q : ↥C =>
      Module.length ↥(Z.presheaf.stalk (z q)) ↥(Z.presheaf.stalk (z q))
    (∀ q : ↥C, len q ≠ ⊤ ∧ (l q.val : ℕ∞) = len q ∧ (len q).toNat = l q.val) ∧
    AlgebraicCycle.map j
      (fun a : R => topologicalKrullDim ↥(closure ({a} : Set R)))
      (fun b : B => topologicalKrullDim ↥(closure ({b} : Set B)))
      (∑ q : ↥C, single (x q) (len q).toNat : AlgebraicCycle R ℕ) = D := by
  have hxeq : x = fun q => i (z q) := funext fun q => (hx q).symm
  subst x
  intro len
  have hord : ∀ q : ↥C, Ring.ord ↥(R.presheaf.stalk (i (z q))) (g q) = len q := by
    intro q
    exact n9ZeroSchemeStalkOrder i (z q) (g q) (hker q)
  have hw : ∀ q : ↥C, (len q).toNat = l q.val := by
    intro q
    rw [hl q, hord q]
  constructor
  · intro q
    have hf : len q ≠ ⊤ := by
      intro ht
      have hp := hpos q
      rw [← hw q, ht, ENat.toNat_top] at hp
      exact (lt_irrefl 0) hp
    refine ⟨hf, ?_, hw q⟩
    rw [← hw q, ENat.coe_toNat hf]
  · refine ((n9ClosedImmersionCyclePushforward j).2 C (fun q => i (z q))
        (fun q => (len q).toNat)).trans ?_
    rw [hD]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [hord q]
