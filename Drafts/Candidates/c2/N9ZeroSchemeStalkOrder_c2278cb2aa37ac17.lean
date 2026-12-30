import Mathlib

theorem Q484.Local.n9ZeroSchemeStalkOrder :
open CategoryTheory AlgebraicGeometry in
∀ {Z R : Scheme.{0}} (j : Z ⟶ R) [IsClosedImmersion j] (z : Z)
    (g : ↥(R.presheaf.stalk (j z)))
    (hker : RingHom.ker (j.stalkMap z).hom =
      Ideal.span ({g} : Set ↥(R.presheaf.stalk (j z)))),
    Ring.ord ↥(R.presheaf.stalk (j z)) g =
      Module.length ↥(Z.presheaf.stalk z) ↥(Z.presheaf.stalk z) := by
  intro Z R j _ z g hker
  let S := ↥(R.presheaf.stalk (j z))
  let A := ↥(Z.presheaf.stalk z)
  let f : S →+* A := (j.stalkMap z).hom
  let I := RingHom.ker f
  let q : (S ⧸ I) ≃+* A := RingHom.quotientKerEquivOfSurjective (f := f) (j.stalkMap_surjective z)
  haveI := RingHomInvPair.of_ringEquiv q
  haveI := RingHomInvPair.symm (q : (S ⧸ I) →+* A) (q.symm : A →+* (S ⧸ I))
  unfold Ring.ord
  rw [← hker]
  change Module.length S (S ⧸ I) = Module.length A A
  rw [Module.length_eq_of_surjective (S := S) (R := S ⧸ I) Ideal.Quotient.mk_surjective]
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComap q.toSemilinearEquiv)
