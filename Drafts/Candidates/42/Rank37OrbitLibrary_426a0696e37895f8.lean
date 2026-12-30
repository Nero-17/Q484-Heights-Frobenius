import Q484.Curve.SectionTwelveCubic
import Q484.TenBridge.Surface
import Q484.Rank.CounterGeometry
import Q484.Main.SurfaceWeierstrass
import Q484.Rank.CounterPoints

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Q484.TenBridge Q484.TangentBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical

set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Q484.Spread WeierstrassCurve.Projective

theorem n37GeometricOrbitLibrary [DecidableEq (AlgebraicClosure ℚ)]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (g : ambientBase E.variety (AlgebraicClosure ℚ) ⟶ ambientBase E.variety (AlgebraicClosure ℚ)) [IsMonHom g]
    (changeCoords : ∀ y : schemePoints (ambientBase E.variety (AlgebraicClosure ℚ)) (fieldSource (AlgebraicClosure ℚ)),
      let P := c.rep (AlgebraicClosure ℚ) ((extendedPoints E).symm y)
      let Q := c.rep (AlgebraicClosure ℚ) ((extendedPoints E).symm (Additive.ofMul (y.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2]) :
    let A := powerBaseObject E
    ∃ J : A.points →+ A.points,
      (∀ y, (J y).toMul = y.toMul ≫ g) ∧
      (∀ y, J (J y) = -y) ∧
      (∀ y, J (J (J (J y))) = y) ∧
      Function.LeftInverse (fun y => -(J y)) J ∧
      Function.RightInverse (fun y => -(J y)) J ∧
      (∀ y, (∀ n : ℤ, n • y = 0 → n = 0) →
        ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → a • y + b • J y ≠ 0) ∧
      (∀ {G : Type} [AddCommGroup G] (ρ : G →+ A.points) (X : Fin 2 → G)
        (P : A.points), ρ (X 0) = P → (ρ (X 1)).toMul = P.toMul ≫ g →
        (∀ n : ℤ, n • P = 0 → n = 0) →
        ∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0) := by
  intro A
  let e : (descentCurve (AlgebraicClosure ℚ)).Point ≃+ A.points :=
    (c.coordinates.t (AlgebraicClosure ℚ)).symm.trans (extendedPoints E)
  let cm := ellipticCM algebraicI algebraicI_sq
  let J : A.points →+ A.points :=
    e.toAddMonoidHom.comp (cm.comp e.symm.toAddMonoidHom)
  have act (y : A.points) : (J y).toMul = y.toMul ≫ g := by
    have h : cm (e.symm y) = e.symm (Additive.ofMul (y.toMul ≫ g)) :=
      cubicCM_triple _ _ (changeCoords y)
    have he := congrArg e h
    rw [AddEquiv.apply_symm_apply] at he
    exact congrArg Additive.toMul he
  have square (y : A.points) : J (J y) = -y := by
    change e (cm (e.symm (e (cm (e.symm y))))) = -y
    have hh : cm (cm (e.symm y)) = -(e.symm y) :=
      ellipticCM_square algebraicI algebraicI_sq _
    rw [AddEquiv.symm_apply_apply, hh, map_neg, AddEquiv.apply_symm_apply]
  refine ⟨J, act, square, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [square (J (J y)), square, neg_neg]
  · intro y
    exact (congrArg Neg.neg (square y)).trans (neg_neg y)
  · intro y
    change J (-(J y)) = y
    rw [map_neg, square, neg_neg]
  · intro y hy a b hab h
    obtain ⟨ha,hb⟩ := counter_point_independence y J (square y) hy a b h
    exact hab.elim (fun hne => hne ha) (fun hne => hne hb)
  · intro G _ ρ X P h₀ h₁ hinf a b h
    have hQ : ρ (X 1) = J P :=
      congrArg Additive.ofMul (h₁.trans (act P).symm)
    apply counter_point_independence P J (square P) hinf a b
    have hp := congrArg ρ h
    rw [map_add, map_zsmul, map_zsmul, map_zero, h₀, hQ] at hp
    exact hp

#print axioms n37GeometricOrbitLibrary
end Q484.Unnumbered
