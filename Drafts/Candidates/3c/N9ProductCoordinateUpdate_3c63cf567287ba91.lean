import Mathlib
import Q484.Local.IncidenceMap
import Q484.Geometry.AbelianTopology
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem Q484.Local.n9ProductCoordinateUpdate :
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local in
∀ {K : Type} [Field K] (A : AbelianVariety K) (k N : ℕ)
    (hfin : AlgebraicGeometry.IsFinite (A.multiplication (N : ℤ)).left) (i : Fin k),
    let π := fun t : Fin k => Pi.π (fun _ : Fin k => A.variety) t
    let u : incidencePower (Fin k) A.variety ⟶ incidencePower (Fin k) A.variety :=
      Pi.lift (fun t : Fin k => if t = i then π t ≫ A.multiplication (N : ℤ) else π t)
    IsPullback u (π i) (π i) (A.multiplication (N : ℤ)) ∧
      AlgebraicGeometry.IsFinite u.left := by
  intro K inst A k N hfin i π u
  have hu (t : Fin k) : u ≫ π t =
      if t = i then π t ≫ A.multiplication (N : ℤ) else π t := by
    exact Pi.lift_comp_π (fun t : Fin k => if t = i then π t ≫ A.multiplication (N : ℤ) else π t) t
  have hw : u ≫ π i = π i ≫ A.multiplication (N : ℤ) := by
    rw [hu, if_pos rfl]
  let lift := fun c : PullbackCone (π i) (A.multiplication (N : ℤ)) =>
    Pi.lift (f := fun _ : Fin k => A.variety)
      (fun t : Fin k => if t = i then c.snd else c.fst ≫ π t)
  have hl (c : PullbackCone (π i) (A.multiplication (N : ℤ))) (t : Fin k) :
      lift c ≫ π t = if t = i then c.snd else c.fst ≫ π t := by
    exact Pi.lift_comp_π (fun t : Fin k => if t = i then c.snd else c.fst ≫ π t) t
  have square : IsPullback u (π i) (π i) (A.multiplication (N : ℤ)) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw lift ?_ ?_ ?_)
    · intro c
      apply Pi.hom_ext
      intro t
      change (lift c ≫ u) ≫ π t = c.fst ≫ π t
      rw [Category.assoc, hu]
      by_cases ht : t = i
      · subst t
        rw [if_pos rfl, ← Category.assoc, hl, if_pos rfl]
        exact c.condition.symm
      · rw [if_neg ht, hl, if_neg ht]
    · intro c
      rw [hl, if_pos rfl]
    · intro c m hm hn
      apply Pi.hom_ext
      intro t
      change m ≫ π t = lift c ≫ π t
      rw [hl]
      by_cases ht : t = i
      · subst t
        rw [if_pos rfl]
        exact hn
      · rw [if_neg ht, ← hm, Category.assoc, hu, if_neg ht]
  refine ⟨square, ?_⟩
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsFinite)
    ((Over.forget (Spec (CommRingCat.of K))).map_isPullback square).flip hfin
