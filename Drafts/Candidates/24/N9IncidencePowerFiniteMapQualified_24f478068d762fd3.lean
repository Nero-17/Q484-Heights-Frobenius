import Mathlib
import Q484.Local.IncidenceMap
import Q484.Geometry.AbelianTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local

theorem Q484.Local.n9IncidencePowerFiniteMap : open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local in
∀ {K : Type} [Field K] (A : AbelianVariety K) (k N : ℕ),
    let π := fun t : Fin k => Pi.π (fun _ : Fin k => A.variety) t
    let u := fun i : Fin k =>
      (Pi.lift (fun t : Fin k => if t = i then π t ≫ A.multiplication (N : ℤ) else π t) :
        incidencePower (Fin k) A.variety ⟶ incidencePower (Fin k) A.variety)
    (∀ i : Fin k, AlgebraicGeometry.IsFinite (u i).left) →
    let m := CategoryTheory.Limits.Pi.map (f := fun _ : Fin k => A.variety) (g := fun _ : Fin k => A.variety)
      (fun _ : Fin k => A.multiplication (N : ℤ))
    AlgebraicGeometry.IsFinite m.left ∧
      ∀ t : Fin k, m ≫ π t = π t ≫ A.multiplication (N : ℤ) := by
  intro K _ A k N π u hu m
  have build (S : Finset (Fin k)) :
      ∃ v : incidencePower (Fin k) A.variety ⟶ incidencePower (Fin k) A.variety,
        AlgebraicGeometry.IsFinite v.left ∧
        ∀ t : Fin k, v ≫ π t = if t ∈ S then π t ≫ A.multiplication (N : ℤ) else π t := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨𝟙 _, ?_, ?_⟩
      · rw [Over.id_left]
        infer_instance
      · intro t
        simp
    | @insert i S hi ih =>
      obtain ⟨v, hv, hp⟩ := ih
      refine ⟨v ≫ u i, ?_, ?_⟩
      · rw [Over.comp_left]
        have hfi := hu i
        infer_instance
      · intro t
        have hcoord : u i ≫ π t = if t = i then π t ≫ A.multiplication (N : ℤ) else π t :=
          Pi.lift_comp_π (fun b : Fin k => if b = i then π b ≫ A.multiplication (N : ℤ) else π b) t
        rw [Category.assoc, hcoord]
        by_cases h : t = i
        · subst t
          rw [if_pos rfl, ← Category.assoc, hp i, if_neg hi, if_pos (Finset.mem_insert_self _ _)]
        · rw [if_neg h, hp t]
          simp only [Finset.mem_insert, h, false_or]
  have hm : ∀ t : Fin k, m ≫ π t = π t ≫ A.multiplication (N : ℤ) := by
    intro t
    exact Pi.map_π (f := fun _ : Fin k => A.variety) (g := fun _ : Fin k => A.variety)
      (fun _ : Fin k => A.multiplication (N : ℤ)) t
  obtain ⟨v, hv, hp⟩ := build Finset.univ
  have he : v = m := by
    apply Pi.hom_ext
    intro t
    change v ≫ π t = m ≫ π t
    rw [hp t, hm t, if_pos (Finset.mem_univ t)]
  exact ⟨he ▸ hv, hm⟩
