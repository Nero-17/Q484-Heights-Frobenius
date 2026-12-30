import Q484.Katz.Entry77GridSlopeBasis
import Q484.Katz.Entry77GridBasisMatched
open Q484.HeightFull Q484.Crystal Q484.CrystalFull NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22BasisPivotMatched :
open Q484.HeightFull Q484.Crystal Q484.CrystalFull NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height in
open scoped CategoryTheory.MonObj Classical in
∀ (L F K R : Type) [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    [Field K] [Algebra L K] [DecidableEq K] [CharZero K] [Field R] [DecidableEq R]
    (A : AbelianVariety L) (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (_ : ∀ i, s i ≫ E.projection = standardMap A e i)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    (N : ℕ) [NeZero N] (τ : F →ₐ[L] ℂ) (ξ : F →ₐ[L] K)
    (D : WeierstrassCurve R) (W : WeierstrassCurve K)
    (f : killedBy N W.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (V : WeierstrassCurve.Affine ℂ) (vC : ℂ →+ V.Point)
    (_ : ∀ z, data.S z ≠ 0 → ∃ h, vC z = .some (data.X z) (data.Y z/2) h)
    (H : WeierstrassCurve.Affine K) [W.IsElliptic] [H.IsElliptic]
    (h1 : H.a₁ = 0) (h2 : H.a₂ = 0) (h3 : H.a₃ = 0)
    (h4 : H.a₄ = -W.c₄/48) (h6 : H.a₆ = -W.c₆/864)
    (basis : (Fin 2 → ZMod N) ≃+ killedBy N W.toAffine.Point)
    (_ : ∀ t, t ≠ 0 → ∃ x y : F,
        (∃ h, vC ((N : ℚ)⁻¹ • data.Λ ((t 0).val,(t 1).val)) =
          .some (τ x) (τ y) h) ∧
        (∃ h, gridModelEquiv W.toAffine H h1 h2 h3 h4 h6 (basis t).val =
          .some (ξ x) (ξ y) h))
    (β : killedBy N (E.ambientPoints F) ≃+ (Fin 2 → ZMod N))
    (_ : ∀ a : ℤ × ℤ, chosenTowerIncl E τ N (β.symm ![(a.1 : ZMod N),(a.2 : ZMod N)]) =
        data.expV ((N : ℚ)⁻¹ • (data.Λ a,data.quasi a))),
    let π := (β.trans basis).trans f
    ∀ P : killedBy N (E.ambientPoints F), P ≠ 0 →
      ∃ x y : F,
        (∃ hy : (E.project _ P.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (E.project _ P.val) hy = ![x,y,1]) ∧
        (∃ h, gridModelEquiv W.toAffine H h1 h2 h3 h4 h6 (jetLabelPoint f (π P).val) =
          .some (ξ x) (ξ y) h) := by
  intro L F K R _ _ _ _ _ _ _ _ _ _ _ A E e _ s hs c g₂ data N _ τ ξ D W f V vC chart H _ _ h1 h2 h3 h4 h6 basis hb β lift π P hp
  let t := β P
  let a : ℤ × ℤ := ((t 0).val,(t 1).val)
  have hta : ![(a.1 : ZMod N),(a.2 : ZMod N)] = β P := by
    funext j
    fin_cases j <;> simp [a,t]
  have h := lift a
  rw [hta,β.symm_apply_apply] at h
  let z := (N : ℚ)⁻¹ • data.Λ a
  let w := (N : ℚ)⁻¹ • data.quasi a
  have he : data.expV (z,w) = chosenTowerIncl E τ N P := h.symm
  have hne := chosenTowerNonzero E e s c g₂ data τ P hp z w he
  have hproj : E.project _ (changePoint E τ P.val) = data.projC z :=
    (congrArg (E.project (Over.mk (fieldSpecMap L ℂ))) he.symm).trans (markedArchExpProject E e s hs c g₂ data z w)
  obtain ⟨hchart,hpivot⟩ := data.chart z hne
  let y := E.project _ P.val
  have eq : Additive.ofMul (changeArrow τ ≫ y.toMul) = data.projC z := by
    refine Eq.trans ?_ hproj
    exact congrArg Additive.ofMul (Category.assoc (changeArrow τ) P.val.toMul E.projection).symm
  have hch : (changeArrow τ ≫ y.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2 := by
    change (Additive.ofMul (changeArrow τ ≫ y.toMul) : A.pointsOver ℂ).toMul.left _ ∈ _
    rw [eq]
    exact hchart
  have hy := (change_mem τ _ y.toMul).mp hch
  have hcoord (j : Fin 3) : τ (pivotRatios e 2 y hy j) = ![data.X z,data.Y z / 2,1] j := by
    unfold pivotRatios
    rw [change_eval τ _ y.toMul _ hch]
    have aux : ∀ (v : A.pointsOver ℂ) (hv : v = data.projC z)
        (hh : v.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2),
        pivotRatios e 2 v hh j = ![data.X z,data.Y z / 2,1] j := by
      intro v hv
      subst v
      intro hh
      exact congrFun hpivot j
    exact aux _ eq hch
  obtain ⟨x,b,⟨_,hx⟩,hshort⟩ := hb t ((map_ne_zero_iff _ β.injective).mpr hp)
  obtain ⟨_,hg⟩ := chart z (mt (data.hz z).mp hne)
  obtain ⟨hX,hY⟩ := WeierstrassCurve.Affine.Point.some.inj (hg.symm.trans hx)
  have hlabel : jetLabelPoint f (π P).val = (basis t).val := by
    rw [jetLabelPoint_val f _ (π P).property]
    exact congrArg Subtype.val (f.symm_apply_apply (basis t))
  refine ⟨x,b,⟨hy,?_⟩,?_⟩
  · funext j
    apply τ.injective
    refine (hcoord j).trans ?_
    fin_cases j
    · exact hX
    · exact hY
    · exact (map_one τ).symm
  · rw [hlabel]
    exact hshort
