import Mathlib
import Q484.Geometry.BasePoints
import Q484.Geometry.AffineEval

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped TensorProduct Classical
namespace Q484.Projection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
attribute [local instance] sectionAlgebra

variable {K : Type} [Field K] (A : Over (Spec (.of K))) (D : A.left.Opens)

private lemma complexOpenScalarLeg :
    (D.ι ≫ A.hom).appTop ≫ D.topIso.hom =
      (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K Γ(A.left,D)) := by
  have ht : (D.ι ≫ A.hom).appTop = A.hom.appLE ⊤ D (by simp) ≫ D.topIso.inv := by
    have hi : D.ι.appLE D ⊤ D.ι_preimage_self.ge = D.topIso.inv := by
      rw [Scheme.Opens.ι_appLE]
      rfl
    rw [← hi, Scheme.Hom.appLE_comp_appLE]
    exact (Scheme.Hom.appLE_eq_app (D.ι ≫ A.hom) (U := ⊤)).symm
  change _ = (Scheme.ΓSpecIso (.of K)).hom ≫
    (Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ D (by simp)
  rw [ht, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]

theorem n6ComplexOpenGenerators [IsIntegral A.left] (hD : IsAffineOpen D)
    (hne : (D : Set A.left).Nonempty) {ι : Type} (G : ι → Γ(A.left,D))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) G)) (σ : K →+* ℂ) :
    letI := σ.toAlgebra
    let p := pullback.fst A.hom (fieldSpecMap K ℂ)
    let W := p ⁻¹ᵁ D
    letI := sectionAlgebra (A := ambientBase A ℂ) W
    Flat p ∧ IsAffineOpen W ∧ Dense (W : Set (ambientBase A ℂ).left) ∧
    Nonempty (W.toScheme ≅ Spec (.of (ℂ ⊗[K] Γ(A.left,D)))) ∧
    ∃ e : Γ((ambientBase A ℂ).left,W) ≃ₐ[ℂ] (ℂ ⊗[K] Γ(A.left,D)),
      (∀ r, e (p.app D r) = 1 ⊗ₜ[K] r) ∧
      (∀ z, e (algebraMap ℂ _ z) = z ⊗ₜ[K] 1) ∧
      (∀ k, p.app D (algebraMap K Γ(A.left,D) k) = algebraMap ℂ Γ((ambientBase A ℂ).left,W) (σ k)) ∧
      (∀ i, e (p.app D (G i)) = 1 ⊗ₜ[K] G i) ∧
      Function.Surjective (MvPolynomial.aeval (R := ℂ) (fun i => p.app D (G i))) := by
  letI := σ.toAlgebra
  let p := pullback.fst A.hom (fieldSpecMap K ℂ)
  let W := p ⁻¹ᵁ D
  letI := sectionAlgebra (A := ambientBase A ℂ) W
  have hf : Flat (fieldSpecMap K ℂ) ∧ Surjective (fieldSpecMap K ℂ) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K ℂ))).mpr
    change (algebraMap K ℂ).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  letI : Flat (fieldSpecMap K ℂ) := hf.1
  letI : Flat p := by unfold p; infer_instance
  have hdense : Dense (W : Set (ambientBase A ℂ).left) := by
    intro x
    obtain ⟨d, hd⟩ := hne
    obtain ⟨y, hy, he⟩ := Flat.generalizingMap p (genericPoint_specializes (p x))
    have hyD : y ∈ W := by
      change p y ∈ D
      rw [he]
      exact (genericPoint_specializes d).mem_open D.isOpen hd
    exact closure_mono (Set.singleton_subset_iff.mpr hyD) (specializes_iff_mem_closure.mp hy)
  letI : IsAffine D.toScheme := hD
  have pb := (isPullback_morphismRestrict p D).paste_vert
    (IsPullback.of_hasPullback A.hom (fieldSpecMap K ℂ))
  have hW : IsAffineOpen W := IsAffine.of_isPullback pb
  have sq : IsPushout (CommRingCat.ofHom (algebraMap K Γ(A.left,D)))
      (CommRingCat.ofHom (algebraMap K ℂ)) (p.app D)
      (CommRingCat.ofHom (algebraMap ℂ Γ((ambientBase A ℂ).left,W))) := by
    refine (isPushout_appTop_of_isPullback pb).of_iso (Scheme.ΓSpecIso (.of K))
      D.topIso (Scheme.ΓSpecIso (.of ℂ)) W.topIso (complexOpenScalarLeg A D)
      (Scheme.ΓSpecIso_naturality _) ?_ (complexOpenScalarLeg (ambientBase A ℂ) W)
    have ht : (p ∣_ D).appTop = D.topIso.hom ≫ p.app D ≫ W.topIso.inv := by
      rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop,
        Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app]
    rw [ht, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have q := CommRingCat.isPushout_tensorProduct K ℂ Γ(A.left,D)
  let j := sq.flip.isoIsPushout (.of ℂ) Γ(A.left,D) q
  have lc := sq.flip.inl_isoIsPushout_hom (.of ℂ) Γ(A.left,D) q
  have rc := sq.flip.inr_isoIsPushout_hom (.of ℂ) Γ(A.left,D) q
  let e : Γ((ambientBase A ℂ).left,W) ≃ₐ[ℂ] (ℂ ⊗[K] Γ(A.left,D)) :=
    { j.commRingCatIsoToRingEquiv with
      commutes' := fun z => ConcreteCategory.congr_hom lc z }
  have hr (r : Γ(A.left,D)) : e (p.app D r) = 1 ⊗ₜ[K] r :=
    ConcreteCategory.congr_hom rc r
  refine ⟨inferInstance, hW, hdense, ⟨hW.isoSpec ≪≫ Scheme.Spec.mapIso j.symm.op⟩,
    e, hr, fun z => ConcreteCategory.congr_hom lc z,
    fun k => ConcreteCategory.congr_hom sq.w k, fun i => hr (G i), ?_⟩
  have hg : Function.Surjective (MvPolynomial.aeval (R := ℂ)
      (fun i => (1 : ℂ) ⊗ₜ[K] G i)) :=
    (Algebra.Generators.baseChange ℂ (Algebra.Generators.ofSurjective G gen)).aeval_val_surjective
  have eq : e.toAlgHom.comp (MvPolynomial.aeval (R := ℂ) (fun i => p.app D (G i))) =
      MvPolynomial.aeval (R := ℂ) (fun i => (1 : ℂ) ⊗ₜ[K] G i) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hr (G i)
  intro x
  obtain ⟨f, hf'⟩ := hg (e x)
  exact ⟨f, e.injective ((DFunLike.congr_fun eq f).trans hf')⟩

end
end Q484.Projection
