import Mathlib

namespace Q484.Local

theorem n9StalkLengthTransport :
  ∀ {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (g : R) (h : S) (v : Sˣ)
    (_htransition : h = (v : S) * e g),
    Module.length R (R ⧸ Ideal.span ({g} : Set R)) =
      Module.length S (S ⧸ Ideal.span ({h} : Set S)) := by
  intro R S _ _ e g h v htransition
  let I := Ideal.span ({g} : Set R)
  let J := Ideal.span ({h} : Set S)
  have hmap : J = I.map (e : R →+* S) := by
    unfold J I
    rw [htransition, Ideal.span_singleton_mul_left_unit v.isUnit,
      Ideal.map_span, Set.image_singleton]
    <;> rfl
  let q := Ideal.quotientEquiv I J e hmap
  haveI := RingHomInvPair.of_ringEquiv q
  haveI := RingHomInvPair.symm (q : (R ⧸ I) →+* (S ⧸ J))
    (q.symm : (S ⧸ J) →+* (R ⧸ I))
  change Module.length R (R ⧸ I) = Module.length S (S ⧸ J)
  rw [Module.length_eq_of_surjective (S := R) (R := R ⧸ I) Ideal.Quotient.mk_surjective,
    Module.length_eq_of_surjective (S := S) (R := S ⧸ J) Ideal.Quotient.mk_surjective]
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComap q.toSemilinearEquiv)

end Q484.Local
