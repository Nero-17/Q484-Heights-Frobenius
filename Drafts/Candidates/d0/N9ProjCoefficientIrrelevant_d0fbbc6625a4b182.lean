import Mathlib
import Q484.Projection.ProjectiveChart

namespace Q484.Local

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Q484.Projection.ProjectiveChart in
theorem n9ProjCoefficientIrrelevant :
  ∀ (I : Type) {K L : Type} [Field K] [Field L],
    letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    ∀ (g : GradedRingHom (grading I K) (grading I L))
      (hX : ∀ i : I, g (MvPolynomial.X i) = MvPolynomial.X i),
      ∃ h : HomogeneousIdeal.irrelevant (grading I L) ≤
          (HomogeneousIdeal.irrelevant (grading I K)).map g,
        (∀ i : I, Proj.map g h ⁻¹ᵁ U K i = U L i) ∧
        ∀ i : I,
          Proj.awayι (grading I L) (g (MvPolynomial.X i)) (g.2 (degree_X K i)) (by decide) ≫
            Proj.map g h =
          Spec.map (CommRingCat.ofHom (Away.map g (MvPolynomial.X i))) ≫
            Proj.awayι (grading I K) (MvPolynomial.X i) (degree_X K i) (by decide) := by
  intro I K L _ _
  letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro g hX
  have h : HomogeneousIdeal.irrelevant (grading I L) ≤
      (HomogeneousIdeal.irrelevant (grading I K)).map g := by
    change (HomogeneousIdeal.irrelevant (grading I L)).toIdeal ≤
      ((HomogeneousIdeal.irrelevant (grading I K)).map g).toIdeal
    refine le_trans (b := MvPolynomial.idealOfVars I L) ?_ ?_
    · apply (HomogeneousIdeal.toIdeal_irrelevant_le (grading I L)).mpr
      intro n hn y hy
      change y ∈ MvPolynomial.idealOfVars I L
      rw [← pow_one (MvPolynomial.idealOfVars I L), MvPolynomial.mem_pow_idealOfVars_iff]
      intro d hd
      change MvPolynomial.IsHomogeneous y n at hy
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hy (MvPolynomial.mem_support_iff.mp hd)]
      exact hn
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← hX i, HomogeneousIdeal.toIdeal_map]
      exact Ideal.mem_map_of_mem g
        (show MvPolynomial.X i ∈ (HomogeneousIdeal.irrelevant (grading I K)).toIdeal from
          HomogeneousIdeal.mem_irrelevant_of_mem (grading I K) (by decide : 0 < (1 : ℕ)) (degree_X K i))
  refine ⟨h, ?_, ?_⟩
  · intro i
    unfold U
    rw [Proj.map_preimage_basicOpen, hX i]
  · intro i
    exact Proj.awayι_comp_map g h (by decide : 0 < (1 : ℕ)) (MvPolynomial.X i) (degree_X K i)

end Q484.Local
