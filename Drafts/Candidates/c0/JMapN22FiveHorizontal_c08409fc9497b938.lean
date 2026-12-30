import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetModelInvariant
import Q484.CrystalFull.JetSectionShort
import JMapTowerN22path

namespace Q484.Crystal

theorem n22FiveHorizontal {K : Type} [Field K] [CharZero K]
    (c d : Fin 5 → K) (u : K)
    (hu : (Q484.CrystalFull.jetModelFive c d).Δ.eval u ≠ 0)
    (P : ((Q484.CrystalFull.jetModelFive c d).map (Polynomial.evalRingHom u)).toAffine.Point)
    (hp : P ≠ 0) (d_int : K) :
    let J := Q484.CrystalFull.jetModelFive c d
    let E := (J.map (Polynomial.evalRingHom u)).toAffine
    let A := (J.c₄ * Polynomial.C (12 : K)⁻¹).eval u
    let B := (J.c₆ * Polynomial.C (216 : K)⁻¹).eval u
    let A' := (Polynomial.derivative (J.c₄ * Polynomial.C (12 : K)⁻¹)).eval u
    let B' := (Polynomial.derivative (J.c₆ * Polynomial.C (216 : K)⁻¹)).eval u
    let b := d_int + E.a₁/2
    let X := (Q484.CrystalFull.jetSectionShort E P b).x
    let Y := (Q484.CrystalFull.jetSectionShort E P b).y
    let α := (-A^2*A' + 18*B*B') / (4*(A^3 - 27*B^2))
    let β := (-6*A*B' + 9*A'*B) / (2*(A^3 - 27*B^2))
    A^3 - 27*B^2 = J.Δ.eval u ∧
    A' = (Polynomial.derivative J.c₄).eval u / 12 ∧
    B' = (Polynomial.derivative J.c₆).eval u / 216 ∧
    Matrix.trace !![α, β; -A*β/12, -α] = 0 ∧
    2*Y*(β*(6*X^2 - A/2)*b - (3*α + 3*β*X)*Y) =
      (12*X^2 - A)*(β*Y*b - 2*β*X^2 - 2*α*X + A*β/3) - A'*X - B' := by
  intro J E A B A' B' b X Y α β
  have hA : A = E.c₄ / 12 := by
    change (J.c₄ * Polynomial.C (12 : K)⁻¹).eval u =
      (J.map (Polynomial.evalRingHom u)).c₄ / 12
    simp only [WeierstrassCurve.map_c₄, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]
    <;> rfl
  have hB : B = E.c₆ / 216 := by
    change (J.c₆ * Polynomial.C (216 : K)⁻¹).eval u =
      (J.map (Polynomial.evalRingHom u)).c₆ / 216
    simp only [WeierstrassCurve.map_c₆, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]
    <;> rfl
  have hΔ : A^3 - 27*B^2 = J.Δ.eval u := by
    rw [hA, hB]
    have hd := Q484.CrystalFull.jetModel_discriminant (J.map (Polynomial.evalRingHom u))
    rw [WeierstrassCurve.map_Δ] at hd
    change E.c₄^3 - E.c₆^2 = 1728 * J.Δ.eval u at hd
    linear_combination hd / 1728
  refine ⟨hΔ, ?_, ?_, ?_⟩
  · simp [A', Polynomial.derivative_mul, div_eq_mul_inv]
  · simp [B', Polynomial.derivative_mul, div_eq_mul_inv]
  · have curve := Q484.CrystalFull.jetSection_short_curve E P b hp
    rw [show 2 * (E.c₄ / 24) = A by rw [hA]; ring, ← hB] at curve
    exact n22Horizontal A B A' B' X Y b (hΔ.trans_ne hu) curve

end Q484.Crystal
