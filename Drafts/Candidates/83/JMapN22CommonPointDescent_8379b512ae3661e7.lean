import Q484.AddChange.BaseChange

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
theorem Q484.HeightFull.n22CommonPointDescent :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange in
open scoped CategoryTheory.MonObj in
∀ (K F M L C : Type) [Field K] [Field F] [Field M] [Field L] [Field C]
  [Algebra K F] [Algebra K M] [Algebra K L] [Algebra K C]
  (A : AbelianVariety K) (E : VectorExtension A)
  (j : F →ₐ[K] M) (φ : M →ₐ[K] L) (τ : M →ₐ[K] C)
  (Y : E.ambientPoints F) (T : E.ambientPoints M),
  (changePoint E φ T = changePoint E (φ.comp j) Y ↔ T = changePoint E j Y) ∧
  (changePoint E τ T = changePoint E (τ.comp j) Y ↔ T = changePoint E j Y) := by
  intro K F M L C _ _ _ _ _ _ _ _ _ A E j φ τ Y T
  have descend (R : Type) [Field R] [Algebra K R] (g : M →ₐ[K] R) :
      changePoint E g T = changePoint E (g.comp j) Y ↔ T = changePoint E j Y := by
    have arrow : changeArrow g ≫ changeArrow j = changeArrow (g.comp j) := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom j.toRingHom) = _
      rw [← Spec.map_comp]
      rfl
    have comp : changePoint E g (changePoint E j Y) = changePoint E (g.comp j) Y := by
      apply Additive.toMul.injective
      change changeArrow g ≫ changeArrow j ≫ Y.toMul = changeArrow (g.comp j) ≫ Y.toMul
      rw [← Category.assoc, arrow]
    letI : Algebra M R := g.toRingHom.toAlgebra
    letI : Epi (changeArrow g).left := fieldSpecMap_epi M R
    rw [← comp]
    exact (restrictPoints_injective E.total (changeArrow g)).eq_iff
  exact ⟨descend L φ, descend C τ⟩
