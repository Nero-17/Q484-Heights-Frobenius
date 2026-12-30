import Q484.HeightFull.VectorCubicChangeField
import Q484.JointCrystal.Entry75ShortBaseChange
import Q484.CrystalFull.JetLabelLift
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.HeightFull Q484.AddSection Q484.AddGraph Q484.Local Q484.Main Q484.Height Q484.CrystalFull Q484.Projection.ProjectiveChart Q484.JointCrystal WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22ShortLabelAgreement :
open Q484.AddChange Q484.Projection.ProjectiveChart Q484.Main Q484.AddGraph Q484.AddSection Q484.Local CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.HeightFull Q484.CrystalFull Q484.JointCrystal WeierstrassCurve.Affine in
open scoped CategoryTheory.MonObj in
∀ (L F K R : Type) [Field L] [CharZero L] [Field F] [CharZero F] [Field K] [CharZero K]
  [Field R] [Algebra L F] [Algebra L K] [DecidableEq F] [DecidableEq K] [DecidableEq R]
  (A : AbelianVariety L) (E : VectorExtension A) («η» : F →ₐ[L] K)
  (N : ℕ) [NeZero N] (W : WeierstrassCurve.Affine L) [W.IsElliptic]
  (D : WeierstrassCurve R)
  (b : A.pointsOver F ≃+ ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F).Point)
  (f : killedBy N (W.baseChange K).Point ≃+ killedBy N D.toAffine.Point)
  [((markedShort (W.c₄/12) (W.c₆/216)).baseChange F).IsElliptic]
  (e : A.variety.left ⟶ space (Fin 3) L)
  (_ : VectorCubicRep e b)
  (π₁ π₂ : killedBy N (E.ambientPoints F) ≃+ killedBy N D.toAffine.Point)
  (_ : ∀ P : killedBy N (E.ambientPoints F), P ≠ 0 →
    ∃ x y : F,
      (∃ hy : (E.project _ P.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (E.project _ P.val) hy = ![x,y,1]) ∧
      (∃ h, entry75ShortBaseChange W K (jetLabelPoint f (π₁ P).val) =
        .some («η» x) («η» y) h))
  (_ : ∀ P : killedBy N (E.ambientPoints F),
    entry75ShortBaseChange W K (jetLabelPoint f (π₂ P).val) =
      Point.map (W' := markedShort (W.c₄/12) (W.c₆/216)) «η» (b (E.project _ P.val))),
  π₁ = π₂ := by
  intro L F K R _ _ _ _ _ _ _ _ _ _ _ _ A E σ N _ W _ D b f _ e rep π₁ π₂ matched natural
  apply AddEquiv.ext
  intro P
  by_cases hp : P = 0
  · subst P
    exact (AddEquiv.map_zero π₁).trans (AddEquiv.map_zero π₂).symm
  obtain ⟨x,y,⟨hy,hxy⟩,⟨hn,hgrid⟩⟩ := matched P hp
  let Y := E.project _ P.val
  have chart := vectorCubicRepChart e b rep
  have he : jetLabelPoint f (π₁ P).val = jetLabelPoint f (π₂ P).val := by
    apply (entry75ShortBaseChange W K).injective
    rw [hgrid, natural P]
    change _ = Point.map (W' := markedShort (W.c₄/12) (W.c₆/216)) σ (b Y)
    cases hv : b Y with
    | zero =>
      have hz : Y = 0 := b.injective (hv.trans (map_zero b).symm)
      have hmem : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 := hy
      exact False.elim (chart.2 (hz ▸ hmem))
    | some a c h =>
      obtain ⟨_,hx,hy'⟩ := chart.1 Y a c h hv
      have hx' : a = x := hx.symm.trans (congrFun hxy 0)
      have hy'' : c = y := hy'.symm.trans (congrFun hxy 1)
      rw [Point.map_some, Point.some.injEq]
      exact ⟨congrArg σ hx'.symm, congrArg σ hy''.symm⟩
  rw [jetLabelPoint_val f _ (π₁ P).property, jetLabelPoint_val f _ (π₂ P).property] at he
  exact f.symm.injective (Subtype.ext he)
