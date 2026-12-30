import Q484.Geometry.ChartGrowth
open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Arch Q484.Readout Q484.TangentBase Q484.Spread
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

theorem Q484.PositiveSection.atlasN6CutoffUniformRep {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {J : Type} [Fintype J] [DecidableEq J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e]
    [∀ j, Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K j)]
    (hbase : ∀ j, ((affine_U K j).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K j).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K j))))
    (q : ∀ j, poly K j →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K j))
    (hq : ∀ j p, q j p = e.app (U K j) (chartEquiv K j p))
    (bounded : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ S : Set (boundedSpec (q j)), ∀ x : S,
      ∃ z : Fin n → ℂ, ‖z‖ ≤ B ∧ (exp (t.symm z)).toMul ≫ E.projection =
        specFamily (boundedEval (q j) x.val) ≫ projectiveChartMap A.variety e j (hbase j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ φ : Γ(A.variety.left, e ⁻¹ᵁ U K i) →ₐ[K] ℂ,
      ∃ z : Fin n → ℂ, ‖z‖ ≤ B ∧
        (specFamily φ).left ≫ ((affine_U K i).preimage e).fromSpec =
          ((exp (t.symm z)).toMul ≫ E.projection).left := by
  classical
  choose B hB hb using bounded
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro i φ
  obtain ⟨j, x, _, hx⟩ := cover_by_maximal i (fun k => q i (X k))
    (fun j => Γ(A.variety.left, e ⁻¹ᵁ U K j)) q
    (fun ψ => (specFamily ψ).left ≫ ((affine_U K i).preimage e).fromSpec)
    (fun j ψ => (specFamily ψ).left ≫ ((affine_U K j).preimage e).fromSpec)
    (changeProjectivePoint A.variety e hbase q hq i) φ
  obtain ⟨z, hz, he⟩ := hb j Set.univ ⟨x, Set.mem_univ x⟩
  refine ⟨z, hz.trans (Finset.single_le_sum (f := B) (fun k _ => hB k) (Finset.mem_univ j)), ?_⟩
  rw [he]
  exact hx.symm
