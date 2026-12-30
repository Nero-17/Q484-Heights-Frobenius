import Mathlib

open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem Q484.Local.n9OpenKernelGluing {R : Scheme.{0}} (J : R.IdealSheafData)
    (V : R.affineOpens) (a : Γ(R, V.1))
    (ha : J.ideal V = Ideal.span ({a} : Set Γ(R, V.1)))
    (reg : ∀ (x : R) (hx : x ∈ V.1), Function.Injective
      (fun r : ↥(R.presheaf.stalk x) => r * (R.presheaf.germ V.1 x hx).hom a))
    (W : R.Opens) (hw : W ≤ V.1) :
    let b := (R.presheaf.map (homOfLE hw).op).hom a
    RingHom.ker (J.subschemeι.app W).hom = Ideal.span ({b} : Set Γ(R, W)) ∧
    ∀ s : Γ(R, W), (J.subschemeι.app W).hom s = 0 →
      ∃! r : Γ(R, W), r * b = s := by
  intro b
  let t := J.subschemeι
  have restrictZero {U D : R.Opens} (h : D ≤ U) (s : Γ(R, U))
      (hs : (t.app U).hom s = 0) :
      (t.app D).hom ((R.presheaf.map (homOfLE h).op).hom s) = 0 := by
    have e := ConcreteCategory.congr_hom (t.naturality (homOfLE h).op) s
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
    rw [e]
    change (J.subscheme.presheaf.map _).hom ((t.app U).hom s) = 0
    rw [hs, map_zero]
  have divide (s : Γ(R, W)) (hs : (t.app W).hom s = 0) :
      ∃! r : Γ(R, W), r * b = s := by
    let A := {U : R.affineOpens // U.1 ≤ W}
    let U : A → R.Opens := fun i => i.val.1
    have cover : W ≤ ⨆ i, U i := by
      intro x hx
      obtain ⟨_, ⟨D, hD, rfl⟩, h, hd⟩ := R.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨D,hD⟩,hd⟩,h⟩
    have localDiv (i : A) : ∃ r : Γ(R, U i),
        (R.presheaf.map (homOfLE i.property).op).hom s =
        r * (R.presheaf.map (homOfLE (i.property.trans hw)).op).hom a := by
      have h : (R.presheaf.map (homOfLE i.property).op).hom s ∈ J.ideal i.val := by
        rw [← J.ker_subschemeι_app i.val]
        exact restrictZero i.property s hs
      rw [← J.map_ideal (show i.val ≤ V from i.property.trans hw), ha,
        Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
      obtain ⟨r,hr⟩ := h
      exact ⟨r, hr.trans (mul_comm _ _)⟩
    choose r hr using localDiv
    have germEq (i : A) (x : R) (hx : x ∈ U i) :
        (R.presheaf.germ (U i) x hx).hom (r i) *
        (R.presheaf.germ V.1 x (hw (i.property hx))).hom a =
        (R.presheaf.germ W x (i.property hx)).hom s := by
      rw [← R.presheaf.germ_res_apply (homOfLE i.property) x hx s,
        ← R.presheaf.germ_res_apply (homOfLE (i.property.trans hw)) x hx a,
        ← map_mul, ← hr i]
    obtain ⟨u,hu,_⟩ := TopCat.Sheaf.existsUnique_gluing' R.sheaf U W
        (fun i => homOfLE i.property) cover r (by
          intro i j
          apply TopCat.Presheaf.section_ext R.sheaf (U i ⊓ U j)
          intro x hx
          rw [R.presheaf.germ_res_apply, R.presheaf.germ_res_apply]
          exact reg x (hw (i.property hx.1)) ((germEq i x hx.1).trans (germEq j x hx.2).symm))
    have hmul : u * b = s := by
      apply TopCat.Presheaf.section_ext R.sheaf W
      intro x hx
      obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover hx)
      change (R.presheaf.germ W x hx).hom (u * b) = (R.presheaf.germ W x hx).hom s
      rw [map_mul]
      have eu := R.presheaf.germ_res_apply (homOfLE i.property) x hi u
      rw [hu i] at eu
      rw [← eu]
      unfold b
      rw [R.presheaf.germ_res_apply]
      exact germEq i x hi
    refine ⟨u, hmul, ?_⟩
    intro v hv
    apply TopCat.Presheaf.section_ext R.sheaf W
    intro x hx
    have h := congrArg (R.presheaf.germ W x hx).hom (hv.trans hmul.symm)
    change (R.presheaf.germ W x hx).hom (v * b) = (R.presheaf.germ W x hx).hom (u * b) at h
    unfold b at h
    rw [map_mul, map_mul, R.presheaf.germ_res_apply] at h
    exact reg x (hw hx) h
  refine ⟨le_antisymm ?_ ?_, divide⟩
  · intro s hs
    obtain ⟨r,hr,_⟩ := divide s hs
    exact Ideal.mem_span_singleton.mpr ⟨r, hr.symm.trans (mul_comm _ _)⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟩
    apply restrictZero hw a
    change a ∈ RingHom.ker (J.subschemeι.app V.1).hom
    rw [J.ker_subschemeι_app V, ha]
    exact Ideal.subset_span (Set.mem_singleton a)
