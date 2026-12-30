import N9SubschemePrincipalStalkOrder

open CategoryTheory AlgebraicGeometry
namespace Q484.Local

theorem n9SubschemeKernelGenerator
    {R : Scheme.{0}} (J : R.IdealSheafData) (z : J.subscheme)
    (U : R.Opens) (hU : IsAffineOpen U) (hz : J.subschemeι z ∈ U)
    (a : Γ(R, U))
    (ha : J.ideal ⟨U, hU⟩ = Ideal.span ({a} : Set Γ(R, U))) :
    let S := ↥(R.presheaf.stalk (J.subschemeι z))
    let g : S := (R.presheaf.germ U (J.subschemeι z) hz).hom a
    Function.Injective (fun b : S => b * g) →
      ∃ e : S ≃ₗ[S] ↥(RingHom.ker (J.subschemeι.stalkMap z).hom),
        ∀ b : S, (e b : S) = b * g := by
  intro S g hreg
  let K : Ideal S := RingHom.ker (J.subschemeι.stalkMap z).hom
  have hk : K = Ideal.span ({g} : Set S) :=
    (n9SubschemePrincipalStalkOrder J z U hU hz a ha).1
  have hg : g ∈ K := hk.symm ▸ (Ideal.subset_span (Set.mem_singleton g) :
    g ∈ Ideal.span ({g} : Set S))
  let f : S →ₗ[S] K :=
    { toFun := fun b => ⟨b * g, K.mul_mem_left b hg⟩
      map_add' := fun b c => Subtype.ext (add_mul b c g)
      map_smul' := fun b c => Subtype.ext (mul_assoc b c g) }
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      exact hreg (congrArg Subtype.val h)
    · intro y
      have hy := y.property
      rw [hk, Ideal.mem_span_singleton] at hy
      obtain ⟨b, hb⟩ := hy
      exact ⟨b, Subtype.ext ((mul_comm b g).trans hb.symm)⟩
  exact ⟨LinearEquiv.ofBijective f hf, fun _ => rfl⟩

end Q484.Local
