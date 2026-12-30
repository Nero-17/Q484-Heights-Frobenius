import Q484.HeightFull.ActionArchOriginal

open Q484.HeightFull CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.AddGraph Q484.Height.MarkedProjection Q484.Crystal Q484.Division Q484.Curve Q484.Main in
open scoped CategoryTheory.MonObj Classical in
theorem Q484.HeightFull.n4ArchFiberNormalized :
∀ {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
  (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
  (he : e ≫ projection (Fin 3) L = A.variety.hom)
  (s : ∀ i, standardObject A e i ⟶ E.total)
  (deg : E.degree = 1) (c : Fin E.degree → L) (j : Fin E.degree)
  (hn : c j ≠ 0) (readout : VectorArchReadout e E s c j)
  (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
  (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
  (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
    ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
      HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z),
  ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
    ∃ data : MarkedArchClassical E e s (c j) g₂,
      0 < (data.periods.a / data.periods.b).im ∧
      data.X = FW.wp data.periods ∧
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      (∀ z w, E.project _ (data.expV (z,w)) = data.projC z) := by
  intro L _ _ A E e _ he s deg c j hn readout g₂ g₃ _ image family σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  obtain ⟨r, norm⟩ := family σ
  obtain ⟨data, ho, hX, _, _, _, hζ, hp, _⟩ :=
    markedArchOrientedShared E e he s deg c j hn readout g₂ g₃ image r norm
  exact ⟨data, ho, hX, hζ, hp⟩
