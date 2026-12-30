import JActualTower1549LocalImage
namespace Q484.Curve
noncomputable section
open scoped Classical
open Module WeierstrassCurve.Affine
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

set_option maxHeartbeats 700000 in
theorem tower1615LocalIso
    [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c) :
    let loc := (onModTwo (descentPointMap (algebraMap DescentField DescentCompletion))).comp
      (LinearMap.ker (onModTwo globalPointTrace)).subtype
    ∃ e : LinearMap.range loc ≃ₗ[ZMod 2]
        LinearMap.range ((kummerFirstModTwo DescentCompletion).comp loc),
      ∀ x : LinearMap.range loc, (e x).val = kummerFirstModTwo DescentCompletion x.val := by
  intro loc
  obtain ⟨hi,hr,hk⟩ := tower1549LocalImage l il fl c ic fc
  obtain ⟨p,_⟩ := tower1512TracePair l il fl c ic fc
  letI : FiniteDimensional (ZMod 2) (LinearMap.ker (onModTwo globalPointTrace)) :=
    FiniteDimensional.of_injective p.symm.toLinearMap p.symm.injective
  let f := (kummerFirstModTwo DescentCompletion).comp loc
  have hs : Function.Surjective f.rangeRestrict := by
    intro y
    obtain ⟨z,hz⟩ := y.property
    exact ⟨z,Subtype.ext hz⟩
  have hd : finrank (ZMod 2) (LinearMap.ker (onModTwo globalPointTrace)) =
      finrank (ZMod 2) (LinearMap.range f) :=
    (LinearEquiv.ofInjective loc hi).finrank_eq.trans (hr.trans hk.symm)
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.rangeRestrict) hd).mpr hs
  let e := (LinearEquiv.ofInjective loc hi).symm.trans
    (LinearEquiv.ofBijective f.rangeRestrict ⟨hj,hs⟩)
  refine ⟨e, ?_⟩
  intro x
  have he := (LinearEquiv.ofInjective loc hi).apply_symm_apply x
  exact congrArg (kummerFirstModTwo DescentCompletion) (congrArg Subtype.val he)

#print axioms tower1615LocalIso
end
end Q484.Curve
