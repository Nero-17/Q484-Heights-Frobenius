import Q484.Katz.Entry77GridSlopeXY
import Q484.HeightFull.VectorCubicChangeField
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.HeightFull Q484.AddSection Q484.AddGraph Q484.Local Q484.Main Q484.Height Q484.CrystalFull Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22ProjectedResidueLabel :
open Q484.Height.MarkedProjection Q484.Main Q484.AddGraph Q484.Local Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Height Q484.AddSection Q484.AddChange Q484.Geometry Q484.Projection.ProjectiveChart CategoryTheory AlgebraicGeometry in
open scoped CategoryTheory.MonObj Classical in
∀ (L F K R : Type) [Field L] [Field F] [Field K] [Field R]
    [Algebra L F] [Algebra L K] [DecidableEq K] [DecidableEq R] [CharZero K]
    (A : AbelianVariety L) (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L)
    (N : ℕ) («η» : F →ₐ[L] K) (D : WeierstrassCurve R) (W : WeierstrassCurve K)
    (f : killedBy N W.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (π : killedBy N (E.ambientPoints F) ≃+ killedBy N D.toAffine.Point)
    (H : WeierstrassCurve.Affine K) [W.IsElliptic] [H.IsElliptic]
    (h1 : H.a₁ = 0) (h2 : H.a₂ = 0) (h3 : H.a₃ = 0)
    (h4 : H.a₄ = -W.c₄/48) (h6 : H.a₆ = -W.c₆/864)
    (_ : ∀ P : killedBy N (E.ambientPoints F), P ≠ 0 →
      ∃ x y : F,
        (∃ hy : (E.project _ P.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (E.project _ P.val) hy = ![x,y,1]) ∧
        (∃ h, gridModelEquiv W.toAffine H h1 h2 h3 h4 h6 (jetLabelPoint f (π P).val) =
          .some («η» x) («η» y) h))
    (u : A.pointsOver K ≃+ W.toAffine.Point)
    (_ : VectorCubicRep e (u.trans (gridModelEquiv W.toAffine H h1 h2 h3 h4 h6)))
    (r : W.toAffine.Point → D.toAffine.Point)
    (_ : ∀ Q, (f Q).val = r Q.val),
    ∀ P : killedBy N (E.ambientPoints F), P ≠ 0 →
      let Q := u (E.project _ (changePoint E «η» P.val))
      Q = jetLabelPoint f (π P).val ∧ r Q = (π P).val := by
  intro L F K R _ _ _ _ _ _ _ _ _ A E e N σ D W f π H _ _ h1 h2 h3 h4 h6 matched u rep r red P hp Q
  obtain ⟨x,y,⟨hy,hxy⟩,⟨hn,hgrid⟩⟩ := matched P hp
  let g := gridModelEquiv W.toAffine H h1 h2 h3 h4 h6
  let v := u.trans g
  let Y := E.project _ P.val
  let Z : A.pointsOver K := Additive.ofMul (changeArrow σ ≫ Y.toMul)
  have hz : E.project _ (changePoint E σ P.val) = Z := by
    apply Additive.toMul.injective
    exact Category.assoc (changeArrow σ) P.val.toMul E.projection
  have hm : Z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2 :=
    (change_mem σ _ Y.toMul).mpr hy
  have heval (j : Fin 3) : σ (pivotRatios e 2 Y hy j) = pivotRatios e 2 Z hm j := by
    unfold pivotRatios
    exact change_eval σ _ Y.toMul hy hm _
  have chart := vectorCubicRepChart e v rep
  have point : Q = jetLabelPoint f (π P).val := by
    apply g.injective
    change g (u (E.project _ (changePoint E σ P.val))) = _
    rw [hz]
    change v Z = gridModelEquiv W.toAffine H h1 h2 h3 h4 h6 (jetLabelPoint f (π P).val)
    rw [hgrid]
    cases hv : v Z with
    | zero =>
      have hz0 : Z = 0 := v.injective (hv.trans (map_zero v).symm)
      exact False.elim (chart.2 (hz0 ▸ hm))
    | some a b h =>
      obtain ⟨_,hx,hy'⟩ := chart.1 Z a b h hv
      have hx' : a = σ x := hx.symm.trans ((heval 0).symm.trans (congrArg σ (congrFun hxy 0)))
      have hy'' : b = σ y := hy'.symm.trans ((heval 1).symm.trans (congrArg σ (congrFun hxy 1)))
      exact WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr ⟨hx',hy''⟩
  refine ⟨point, ?_⟩
  rw [point, jetLabelPoint_val f _ (π P).property]
  exact (red (f.symm (π P))).symm.trans (congrArg Subtype.val (f.apply_symm_apply (π P)))
