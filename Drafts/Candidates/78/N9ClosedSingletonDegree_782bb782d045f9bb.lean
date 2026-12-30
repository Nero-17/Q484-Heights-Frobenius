import Mathlib
import Q484.Curve.StollScheme

open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ClosedSingletonDegree :
open CategoryTheory AlgebraicGeometry in
open scoped Classical in
∀ {L : Type} [Field L] [IsAlgClosed L]
    (X : Over (Spec (.of L))) [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [CompactSpace X.left] (P : Finset X.left)
    (hc : ∀ p ∈ P, IsClosed ({p} : Set X.left)),
    ∀ p ∈ P, X.hom.residueDegree p = 1 ∧
      ∀ r : ℕ, AlgebraicCycle.degree X.hom
        (Function.locallyFinsuppWithin.single p r : AlgebraicCycle X.left ℕ) = r := by
  intro L _ _ X _ _ _ P hc p hp
  have hclosed : p ∈ closedPoints X.left := hc p hp
  rw [← Q484.Curve.stoll_support_range X] at hclosed
  obtain ⟨v, hv⟩ := hclosed
  have hdeg : X.hom.residueDegree p = 1 := by
    rw [← hv]
    let y : PrimeSpectrum L := ⊥
    change X.hom.residueDegree (v.left y) = 1
    have hs : ∀ f : Spec (.of L) ⟶ Spec (.of L), f = 𝟙 _ →
        Function.Surjective (f.residueFieldMap y) := by
      intro f hf
      subst f
      rw [Scheme.residueFieldMap_id]
      exact fun z => ⟨z, rfl⟩
    have hcomp := hs (v.left ≫ X.hom) (Over.w v)
    rw [Scheme.residueFieldMap_comp] at hcomp
    have hbij : Function.Bijective (X.hom.residueFieldMap (v.left y)) := by
      refine ⟨(X.hom.residueFieldMap (v.left y)).hom.injective, ?_⟩
      intro z
      obtain ⟨a, ha⟩ := hcomp ((v.left.residueFieldMap y) z)
      exact ⟨a, (v.left.residueFieldMap y).hom.injective ha⟩
    letI := (X.hom.residueFieldMap (v.left y)).hom.toAlgebra
    exact Module.finrank_of_bijective_algebraMap hbij
  refine ⟨hdeg, fun r => ?_⟩
  rw [AlgebraicCycle.degree_single, hdeg, one_smul]
