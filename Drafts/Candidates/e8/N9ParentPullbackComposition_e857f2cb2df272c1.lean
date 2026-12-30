import Mathlib

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

theorem Q484.Local.n9ParentPullbackComposition
    {R B P : Scheme.{0}} (j : R ⟶ B) (μ : B ⟶ B) (e : B ⟶ P)
    (M : P.Modules) :
    Nonempty (((pullback j).obj ((pullback μ).obj ((pullback e).obj M))) ≅
      (pullback (j ≫ μ ≫ e)).obj M) :=
  ⟨(pullback j).mapIso ((pullbackComp μ e).app M) ≪≫
    (pullbackComp j (μ ≫ e)).app M⟩
