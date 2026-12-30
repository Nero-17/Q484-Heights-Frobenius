import Mathlib
import Q484.Geometry.AbelianTopology
import JMapSevenN9FWAbelianSpecialization
import Q484.Projection.ProjectiveChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
theorem Q484.Local.n9ActualProductEmbeddingBaseChange :
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart in
∀ (I : Type) {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (k : ℕ)
    (u : space I L ⟶ space I K)
    (hpb : IsPullback u (projection I L) (projection I K) s),
    let B₀ := n9FWActualAbelian (L := K) A (𝟙 (Spec (CommRingCat.of K))) k
    let B := n9FWActualAbelian A s k
    let P := incidencePower (Fin k) A.variety
    ∀ (e₀ : B₀.variety.left ⟶ space I K) [IsClosedImmersion e₀]
      (he₀ : e₀ ≫ projection I K = B₀.variety.hom),
      ∃ e : B.variety.left ⟶ space I L, IsClosedImmersion e ∧
        e ≫ projection I L = B.variety.hom ∧
        e ≫ u = pullback.fst P.hom s ≫ (Over.pullbackId.app P).inv.left ≫ e₀ := by
  intro I K L _ _ A s k u hpb B₀ B P e₀ heClosed he₀
  let w : P ⟶ Over.mk (projection I K) :=
    Over.homMk ((Over.pullbackId.app P).inv.left ≫ e₀) (by
      change ((Over.pullbackId.app P).inv.left ≫ e₀) ≫ projection I K = P.hom
      rw [Category.assoc, he₀]
      exact Over.w (Over.pullbackId.app P).inv)
  have hw : IsClosedImmersion w.left := by
    change IsClosedImmersion ((Over.pullbackId.app P).inv.left ≫ e₀)
    haveI : IsIso (Over.pullbackId.app P).inv.left :=
      (Over.forget _).map_isIso (Over.pullbackId.app P).inv
    infer_instance
  let j := ((Over.pullback s).map w).left
  haveI : IsClosedImmersion j :=
    MorphismProperty.overPullbackMap (P := @IsClosedImmersion) s w hw
  refine ⟨j ≫ hpb.isoPullback.inv, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, hpb.isoPullback_inv_snd]
    exact Over.w ((Over.pullback s).map w)
  · rw [Category.assoc, hpb.isoPullback_inv_fst]
    exact pullback.lift_fst (f := projection I K) (g := s) (pullback.fst P.hom s ≫ w.left)
      (pullback.snd P.hom s) (by rw [Category.assoc, show w.left ≫ projection I K = P.hom from Over.w w, pullback.condition])
