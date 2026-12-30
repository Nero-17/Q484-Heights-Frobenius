import Mathlib

open AlgebraicGeometry CategoryTheory
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false in
theorem n9AffineIdealGlue {R : Scheme.{0}} [QuasiSeparatedSpace R]
    {I : Type} [Finite I] (V : I → R.affineOpens) (a : ∀ i, Γ(R, (V i).1))
    (hc : (⨆ i, (V i).1) = ⊤)
    (ho : ∀ (i j : I) (W : R.Opens) (hi : W ≤ (V i).1) (hj : W ≤ (V j).1),
      Ideal.map (R.presheaf.map (homOfLE hi).op).hom
        (Ideal.span ({a i} : Set Γ(R, (V i).1))) =
      Ideal.map (R.presheaf.map (homOfLE hj).op).hom
        (Ideal.span ({a j} : Set Γ(R, (V j).1)))) :
    ∃! J : R.IdealSheafData, ∀ i,
      J.ideal (V i) = Ideal.span ({a i} : Set Γ(R, (V i).1)) := by
  let A := fun i => Ideal.span ({a i} : Set Γ(R, (V i).1))
  let φ : ∀ i, Γ(R, (V i).1) ⟶ CommRingCat.of (Γ(R, (V i).1) ⧸ A i) :=
    fun i => CommRingCat.ofHom (Ideal.Quotient.mk (A i))
  let f := fun i => Spec.map (φ i) ≫ (V i).2.fromSpec
  have htop (i : I) : f i ⁻¹ᵁ (V i).1 = ⊤ := by
    simp only [f, Scheme.Hom.comp_preimage, (V i).2.fromSpec_preimage_self, TopologicalSpace.Opens.map_top]
  have hker (i : I) : RingHom.ker ((f i).app (V i).1).hom = A i := by
    let Y := Spec (CommRingCat.of (Γ(R, (V i).1) ⧸ A i))
    let e := Y.presheaf.mapIso (eqToIso (htop i)).symm.op ≪≫ Scheme.ΓSpecIso (CommRingCat.of (Γ(R, (V i).1) ⧸ A i))
    have he : (f i).app (V i).1 ≫ e.hom = φ i := by
      have hs : (V i).2.fromSpec.appLE (V i).1 ⊤ (V i).2.fromSpec_preimage_self.ge =
          (Scheme.ΓSpecIso Γ(R, (V i).1)).inv := by
        rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc,
          ← Functor.map_comp]
        rw [Subsingleton.elim (𝟙 (Opposite.op (⊤ : (Spec Γ(R, (V i).1)).Opens)))
          ((eqToHom (V i).2.fromSpec_preimage_self).op ≫
            (homOfLE (V i).2.fromSpec_preimage_self.ge).op) |>.symm,
          CategoryTheory.Functor.map_id, Category.comp_id]
      have hf : (f i).appLE (V i).1 ⊤ (htop i).ge =
          (Scheme.ΓSpecIso Γ(R, (V i).1)).inv ≫ (Spec.map (φ i)).appTop := by
        rw [← hs, show (Spec.map (φ i)).appTop =
            (Spec.map (φ i)).appLE ⊤ ⊤ le_rfl from Scheme.Hom.app_eq_appLE _,
          Scheme.Hom.appLE_comp_appLE]
        <;> rfl
      change (f i).app (V i).1 ≫ Y.presheaf.map (homOfLE (htop i).ge).op ≫
        (Scheme.ΓSpecIso _).hom = φ i
      rw [← Category.assoc]
      change (f i).appLE (V i).1 ⊤ (htop i).ge ≫ (Scheme.ΓSpecIso _).hom = φ i
      rw [hf, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rw [← RingHom.ker_equiv_comp _ e.commRingCatIsoToRingEquiv,
      RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
      ← CommRingCat.hom_comp, he]
    exact Ideal.mk_ker
  let J := ⨅ i, (f i).ker
  have hj (j : I) : J.ideal (V j) = A j := by
    dsimp only [J]
    rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
    refine le_antisymm ((iInf_le _ j).trans_eq ?_) (le_iInf fun i => ?_)
    · rw [Scheme.Hom.ker_apply, hker]
    rw [Scheme.Hom.ker_apply]
    let W := (V i).1 ⊓ (V j).1
    have hw : f i ⁻¹ᵁ (V j).1 ≤ f i ⁻¹ᵁ W := by
      change _ ≤ (f i ⁻¹ᵁ (V i).1) ⊓ (f i ⁻¹ᵁ (V j).1)
      rw [htop, top_inf_eq]
    have H : Ideal.map (R.presheaf.map (homOfLE (show W ≤ (V i).1 from inf_le_left)).op).hom
        (A i) ≤ RingHom.ker ((f i).appLE W _ hw).hom := by
      rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp,
        Scheme.Hom.map_appLE]
      intro x hx
      have hx' := (hker i).ge hx
      rw [RingHom.mem_ker] at hx' ⊢
      simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, hx', map_zero]
    rw [show Ideal.map _ (A i) = Ideal.map _ (A j) from ho i j W inf_le_left inf_le_right,
      Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp,
      Scheme.Hom.map_appLE, Scheme.Hom.appLE_eq_app] at H
    exact H
  exact ⟨J, hj, fun K hK => Scheme.IdealSheafData.ext_of_iSup_eq_top V hc
    (fun i => (hK i).trans (hj i).symm)⟩

end Q484.Local
