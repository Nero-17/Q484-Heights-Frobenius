import Mathlib

namespace Q484.Height.GeoN29

theorem pureFrame {R S V H : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [AddCommGroup H] [Module S H]
    (v : (R × R) ≃ₗ[R] V) (a : (S × S) ≃ₗ[S] H)
    (reduce : V → H)
    (scalar : ∀ x, reduce (v x) = a (algebraMap R S x.1, algebraMap R S x.2)) :
    ∃! e : TensorProduct R S V ≃ₗ[S] H,
      ∀ z, e (TensorProduct.tmul R 1 z) = reduce z := by
  let b := ((Module.Basis.finTwoProd R).map v).baseChange S
  let d := (Module.Basis.finTwoProd S).map a
  let e := b.equivFun.trans d.equivFun.symm
  have pure : ∀ z, e (TensorProduct.tmul R 1 z) = reduce z := by
    intro z
    obtain ⟨x, rfl⟩ := v.surjective z
    apply d.equivFun.injective
    rw [scalar, show e = b.equivFun.trans d.equivFun.symm from rfl,
      LinearEquiv.trans_apply, d.equivFun.apply_symm_apply]
    funext i
    simp only [b, d, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      Algebra.smul_def, mul_one, Module.Basis.coe_finTwoProd_repr]
    fin_cases i <;> rfl
  refine ⟨e, pure, ?_⟩
  intro f hf
  have same : f.toLinearMap = e.toLinearMap := by
    apply b.ext
    intro i
    change f (b i) = e (b i)
    rw [show b = ((Module.Basis.finTwoProd R).map v).baseChange S from rfl,
      Module.Basis.baseChange_apply, hf, pure]
  exact LinearEquiv.ext (fun x => LinearMap.congr_fun same x)

end Q484.Height.GeoN29
