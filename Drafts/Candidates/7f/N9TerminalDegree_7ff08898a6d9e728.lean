import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q484.Local

theorem n9TerminalDegree :
  ∀ {X Y : AlgebraicGeometry.Scheme.{0}} [CompactSpace X]
    (π : X ⟶ Y) (P : Finset X) (w : ↥P → ℕ)
    (D : AlgebraicGeometry.AlgebraicCycle X ℕ)
    (hsection : ∀ p ∈ P, ∃ v : Y ⟶ X, v ≫ π = 𝟙 Y ∧ ∃ y : Y, v y = p)
    (hon : ∀ p : ↥P, D p.val = w p)
    (hoff : ∀ p : X, p ∉ P → D p = 0),
    (∀ p ∈ P, π.residueDegree p = 1) ∧
    AlgebraicGeometry.AlgebraicCycle.degree π D = (∑ p ∈ P, π.residueDegree p * D p) ∧
    (∑ p ∈ P, π.residueDegree p * D p) = (∑ p ∈ P, D p) ∧
    (∑ p ∈ P, D p) = ∑ p : ↥P, w p := by
  classical
  intro X Y _ π P w D hsection hon hoff
  have hdeg : ∀ p ∈ P, π.residueDegree p = 1 := by
    intro p hp
    obtain ⟨v, hv, y, rfl⟩ := hsection p hp
    have hs : ∀ f : Y ⟶ Y, f = 𝟙 Y → Function.Surjective (f.residueFieldMap y) := by
      intro f hf
      subst f
      rw [Scheme.Hom.residueFieldMap_id]
      exact fun z => ⟨z, rfl⟩
    have hcomp := hs (v ≫ π) hv
    rw [Scheme.Hom.residueFieldMap_comp] at hcomp
    have hbij : Function.Bijective (π.residueFieldMap (v y)) := by
      refine ⟨(π.residueFieldMap (v y)).hom.injective, ?_⟩
      intro z
      obtain ⟨a, ha⟩ := hcomp ((v.residueFieldMap y) z)
      exact ⟨a, (v.residueFieldMap y).hom.injective ha⟩
    letI := (π.residueFieldMap (v y)).hom.toAlgebra
    exact Module.finrank_of_bijective_algebraMap hbij
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · rw [AlgebraicCycle.degree_apply]
    simp only [smul_eq_mul]
    apply finsum_eq_finsetSum_of_support_subset
    intro p hp
    by_contra hn
    exact hp (by simp [hoff p hn])
  · exact Finset.sum_congr rfl fun p hp => by rw [hdeg p hp, one_mul]
  · rw [← Finset.sum_attach P (fun p => D p)]
    exact Finset.sum_congr rfl fun p _ => hon p

end Q484.Local
