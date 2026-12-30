import Mathlib

open CategoryTheory

theorem Q484.Local.n9PullbackSection :
∀ {R B P : AlgebraicGeometry.Scheme.{0}} (j : R ⟶ B) (μ : B ⟶ B) (e : B ⟶ P),
  let iter := (AlgebraicGeometry.Scheme.Modules.pullback e ⋙ AlgebraicGeometry.Scheme.Modules.pullback μ) ⋙ AlgebraicGeometry.Scheme.Modules.pullback j
  let direct := AlgebraicGeometry.Scheme.Modules.pullback (j ≫ μ ≫ e)
  let α : iter ≅ direct := CategoryTheory.Functor.isoWhiskerRight (AlgebraicGeometry.Scheme.Modules.pullbackComp μ e) (AlgebraicGeometry.Scheme.Modules.pullback j) ≪≫ AlgebraicGeometry.Scheme.Modules.pullbackComp j (μ ≫ e)
  ∀ (M H : P.Modules) (s : M ⟶ H) (T : R.Modules) (t : direct.obj H ⟶ T),
    (iter.map s ≫ α.hom.app H = α.hom.app M ≫ direct.map s) ∧
    (direct.map s ≫ t = 0 ↔ iter.map s ≫ α.hom.app H ≫ t = 0) := by
  intro R B P j μ e iter direct α M H s T t
  refine ⟨α.hom.naturality s, ?_⟩
  rw [← Category.assoc, α.hom.naturality s, Category.assoc]
  constructor
  · intro h
    rw [h, CategoryTheory.Limits.comp_zero]
  · intro h
    apply (cancel_epi (α.hom.app M)).mp
    rw [h, CategoryTheory.Limits.comp_zero]
