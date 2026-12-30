import JMilne2Power
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A P : AbelianVariety K} {J : Type}
    (Ï€ : J â†’ (P.variety âŸ¶ A.variety)) [âˆ€ i, IsMonHom (Ï€ i)]
    (h : IsLimit (Fan.mk (f := fun _ : J => A.variety) P.variety Ï€))

include h in
theorem milnePowerFinite [Fintype J] (L : Type) [Field L] [Algebra K L]
    (mw : AddGroup.FG (A.pointsOver L)) : Module.Finite ℤ (P.pointsOver L) := by
  letI : Module.Finite ℤ (A.pointsOver L) := Module.Finite.iff_addGroup_fg.mpr mw
  let e := (milnePowerPoints π h L).symm.toIntLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end Q484.Main
