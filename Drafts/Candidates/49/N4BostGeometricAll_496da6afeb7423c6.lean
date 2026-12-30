import Q484.HeightFull.H23FactorGeom

theorem Q484.HeightFull.n4BostGeometricAll :
    ∀ {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [CharZero K] [IsAlgClosed L]
    (A : Q484.Geometry.AbelianVariety K)
    (G : Q484.Geometry.VectorExtension (Q484.HeightFull.actualBostGeomBaseN7 A L)),
    G.universal → G.degree = 1 →
    (∀ F : Q484.Geometry.VectorExtension A, ∃ (B : Q484.Geometry.VectorExtension (Q484.HeightFull.actualBostGeomBaseN7 A L))
      (e : CategoryTheory.Iso B.total (Q484.Geometry.ambientBase F.total L)),
      CategoryTheory.IsMonHom e.hom ∧
      CategoryTheory.CategoryStruct.comp e.hom ((CategoryTheory.Over.pullback (Q484.Geometry.fieldSpecMap K L)).map F.projection) = B.projection) →
    ∀ E : Q484.Geometry.VectorExtension A, E.degree = 1 → Q484.HeightFull.actualBostLineComparison E L := by
  intro K L _ _ _ _ _ _ A G hu hd realizations
  choose B e hom proj using realizations
  have inv : ∀ F, CategoryTheory.IsMonHom (e F).inv := by
    intro F
    letI : CategoryTheory.IsMonHom (e F).hom := hom F
    infer_instance
  obtain ⟨arrows, unique⟩ :=
    Q484.HeightFull.h23FactorGeom G hu B e hom inv proj
  intro E degree
  exact Q484.HeightFull.actualBostFactorActualN7 E degree G hd arrows unique
