import N4BostGeometricAll
import Q484.Spread.GroupExtension

set_option backward.isDefEq.respectTransparency false in
theorem Q484.HeightFull.n4BostGeometricPull :
    ∀ {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [CharZero K] [IsAlgClosed L]
    (A : Q484.Geometry.AbelianVariety K)
    (G : Q484.Geometry.VectorExtension (Q484.HeightFull.actualBostGeomBaseN7 A L)),
    G.universal → G.degree = 1 →
    ∀ E : Q484.Geometry.VectorExtension A, E.degree = 1 → Q484.HeightFull.actualBostLineComparison E L := by
  intro K L _ _ _ _ _ _ A G hu hd
  refine Q484.HeightFull.n4BostGeometricAll A G hu hd ?_
  intro F
  refine ⟨Q484.Spread.baseChangeExtension L F, CategoryTheory.Iso.refl _, ?_, ?_⟩
  · change CategoryTheory.IsMonHom (CategoryTheory.CategoryStruct.id (Q484.Geometry.ambientBase F.total L))
    infer_instance
  · exact CategoryTheory.Category.id_comp _
