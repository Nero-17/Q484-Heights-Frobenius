import Q484.JointCrystal.Entry75ShortBaseChange
import Q484.HeightComplex.VectorNatural
import Q484.CrystalFull.JetLabelLift

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.HeightFull Q484.CrystalFull Q484.JointCrystal WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22ShortTorsionNaturality :
∀ (L F K R : Type) [Field L] [CharZero L] [Field F] [CharZero F] [Field K] [CharZero K]
  [Field R] [Algebra L F] [Algebra L K] [DecidableEq F] [DecidableEq K] [DecidableEq R]
  (A : AbelianVariety L) (E : VectorExtension A) («η» : F →ₐ[L] K)
  (N : ℕ) [NeZero N] (W : WeierstrassCurve.Affine L) [W.IsElliptic]
  (D : WeierstrassCurve R)
  (b : A.pointsOver F ≃+ ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F).Point)
  (f : killedBy N (W.baseChange K).Point ≃+ killedBy N D.toAffine.Point)
  (_ : Nat.card (killedBy N (E.ambientPoints F)) = N^2)
  (_ : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2),
  ∃ π : killedBy N (E.ambientPoints F) ≃+ killedBy N D.toAffine.Point,
    ∀ P : killedBy N (E.ambientPoints F),
      let Q := b (E.project _ P.val)
      let T := jetLabelPoint f (π P).val
      T = Point.map (W' := W) «η» ((entry75ShortBaseChange W F).symm Q) ∧
      entry75ShortBaseChange W K T =
        Point.map (W' := markedShort (W.c₄/12) (W.c₆/216)) «η» Q ∧
      (P ≠ 0 → (π P).val ≠ 0) := by
  intro L F K R _ _ _ _ _ _ _ _ _ _ _ _ A E «η» N _ W _ D b f hsrc htgt
  let pr : E.ambientPoints F →+ A.pointsOver F := E.project _
  let u := (torsionProjection N (Point.map (W' := W) «η»)).comp
    ((torsionProjection N (entry75ShortBaseChange W F).symm.toAddMonoidHom).comp
      ((torsionProjection N b.toAddMonoidHom).comp (torsionProjection N pr)))
  let g := f.toAddMonoidHom.comp u
  have inj : Function.Injective g := by
    intro X Y h
    apply Subtype.ext
    apply Q484.Height.MarkedProjectionData.vectorLiftUnique E (NeZero.ne N)
    · apply b.injective
      apply (entry75ShortBaseChange W F).symm.injective
      apply Point.map_injective (W' := W) «η»
      exact congrArg Subtype.val (f.injective h)
    · have hx : N • X.val = 0 := X.property
      have hy : N • Y.val = 0 := Y.property
      exact hx.trans hy.symm
  have size : Nat.card (killedBy N D.toAffine.Point) = N^2 := htgt
  letI : Finite (killedBy N D.toAffine.Point) :=
    Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ (NeZero.ne N))
  let π := AddEquiv.ofBijective g ((Nat.bijective_iff_injective_and_card g).mpr
    ⟨inj,hsrc.trans size.symm⟩)
  refine ⟨π, ?_⟩
  intro P
  dsimp only
  have hj : jetLabelPoint f (π P).val = (u P).val := by
    rw [jetLabelPoint_val f _ (π P).property]
    exact congrArg Subtype.val (f.symm_apply_apply (u P))
  refine ⟨hj, ?_, fun hn hz => hn (π.injective (show π P = π 0 from
    (show π P = 0 from Subtype.ext hz).trans (map_zero π).symm))⟩
  have natural (X : (W.baseChange F).Point) :
      entry75ShortBaseChange W K (Point.map (W' := W) «η» X) =
        Point.map (W' := markedShort (W.c₄/12) (W.c₆/216)) «η» (entry75ShortBaseChange W F X) := by
    cases X with
    | zero => rfl
    | some x y h =>
      have hb : «η» (W.baseChange F).b₂ = (W.baseChange K).b₂ := by
        change «η» (W.map (algebraMap L F)).b₂ = (W.map (algebraMap L K)).b₂
        rw [WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₂,«η».commutes]
      have h1 : «η» (W.baseChange F).a₁ = (W.baseChange K).a₁ := «η».commutes W.a₁
      have h3 : «η» (W.baseChange F).a₃ = (W.baseChange K).a₃ := «η».commutes W.a₃
      apply (Point.some.injEq ..).mpr
      change «η» x + (W.baseChange K).b₂ / 12 = «η» (x + (W.baseChange F).b₂ / 12) ∧
        «η» y + ((W.baseChange K).a₁ * «η» x + (W.baseChange K).a₃) / 2 =
          «η» (y + ((W.baseChange F).a₁ * x + (W.baseChange F).a₃) / 2)
      simp only [map_add,map_div₀,map_mul,map_ofNat,hb,h1,h3,and_self]
  rw [hj]
  exact (natural ((entry75ShortBaseChange W F).symm (b (E.project _ P.val)))).trans
    (congrArg (Point.map (W' := markedShort (W.c₄/12) (W.c₆/216)) «η»)
      ((entry75ShortBaseChange W F).apply_symm_apply _))
