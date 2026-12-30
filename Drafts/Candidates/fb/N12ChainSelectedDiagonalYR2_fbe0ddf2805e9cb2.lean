import Q484.HeightFull.Rank61SingleDiagonal
open Q484 Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Upper Q484.AddChange WeierstrassCurve.Affine in
open scoped Classical in
theorem Q484.JointCrystal.chainSelectedDiagonalYN12 :
∀ {I K F A B : Type} [LinearOrder I] [Field K] [Field F] [DecidableEq K] [DecidableEq F] [Algebra K F]
    (W : WeierstrassCurve.Affine K) (orig : I → A) (f : A → W.Point)
    (restrict : A → B) (φ : B → Point (W.baseChange F))
    (ground : ∀ x, φ (restrict x) = abscissaPoint W (algebraMap K F) (f x))
    (mark : ∀ i : I, upperMarks i → B) (markEq : ∀ i j, mark i j = restrict (orig j.val))
    (t : ∀ i : I, upperMarks i → K)
    (ht : ∀ i j, markedY (φ (mark i j)) = algebraMap K F (t i j))
    (ys : ∀ i, Labels (upperMarks (I:=I)) i → K)
    (hys : ys = marks (fun (i : I) (j : upperMarks i) => markedY (f (orig j.val)))),
    let tfield := fun j => t j ⟨j,le_rfl⟩
    (∀ i j, t i j = tfield j.val) ∧
    ys = marks (fun (i : I) (j : upperMarks i) => tfield j.val) := by
  intro I K F A B _ _ _ _ _ _ W orig f restrict φ ground mark markEq t ht ys hys tfield
  have baseY (Q : W.Point) : markedY (abscissaPoint W (algebraMap K F) Q) =
      algebraMap K F (markedY Q) := by
    cases Q with
    | zero => exact (map_zero _).symm
    | some x y h =>
      change 2 * algebraMap K F y = algebraMap K F (2*y)
      rw [map_mul,map_ofNat]
  have eq (i : I) (j : upperMarks i) : t i j = markedY (f (orig j.val)) := by
    apply (algebraMap K F).injective
    rw [← ht,markEq,ground,baseY]
  have diag (j : I) : tfield j = markedY (f (orig j)) := eq j ⟨j,le_rfl⟩
  refine ⟨fun i j => (eq i j).trans (diag j.val).symm, ?_⟩
  rw [hys]
  apply congrArg (marks (K := upperMarks (I := I)))
  funext i j
  exact (diag j.val).symm
