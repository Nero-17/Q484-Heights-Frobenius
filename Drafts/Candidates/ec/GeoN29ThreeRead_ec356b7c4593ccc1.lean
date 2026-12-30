import Mathlib

open CategoryTheory MulOpposite
namespace Q484.Height.GeoN29

theorem threeRead {C : Type*} [Category C] {K D H S : Type}
    [Field K] [CharZero K] [Ring D] [Algebra ℚ D] [Ring S]
    [AddCommGroup H] [Module K H] {A : C}
    (F : Cᵒᵖ ⥤ ModuleCat.{0} K) (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (p : Dᵐᵒᵖ →+* Module.End K H) (inclD : S →+* D)
    (point : S → (A ⟶ A) → Prop)
    (geo : ∀ s : S, ∃ c : A ⟶ A, point s c ∧
      x.toLinearMap.comp ((F.map c.op).hom.comp x.symm.toLinearMap) = p (op (inclD s))) :
    letI : Algebra ℚ (Module.End K H) :=
      Algebra.compHom (Module.End K H) (algebraMap ℚ K)
    ∃ ρ : Dᵐᵒᵖ →ₐ[ℚ] Module.End K H,
      ρ = p.toRatAlgHom ∧ ρ.toRingHom = p ∧
      (∀ (s : S) (c : A ⟶ A),
        x.toLinearMap.comp ((F.map c.op).hom.comp x.symm.toLinearMap) = p (op (inclD s)) ↔
        x.toLinearMap.comp ((F.map c.op).hom.comp x.symm.toLinearMap) = ρ (op (inclD s))) ∧
      ∀ s : S, ∃ c : A ⟶ A, point s c ∧
        x.toLinearMap.comp ((F.map c.op).hom.comp x.symm.toLinearMap) = ρ (op (inclD s)) :=
  letI : Algebra ℚ (Module.End K H) :=
    Algebra.compHom (Module.End K H) (algebraMap ℚ K)
  ⟨p.toRatAlgHom, rfl, rfl, fun _ _ => Iff.rfl, geo⟩

end Q484.Height.GeoN29
