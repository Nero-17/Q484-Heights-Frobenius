import JMapTowerN22path
import Q484.CrystalFull.JetSectionShort

namespace Q484.Crystal

theorem n22ShortHorizontal {K : Type} [Field K] [CharZero K]
    (E : WeierstrassCurve.Affine K) (P : E.Point) (hp : P ≠ 0)
    (d_int A' B' : K) (hΔ : (E.c₄/12)^3 - 27*(E.c₆/216)^2 ≠ 0) :
    let A := E.c₄/12
    let B := E.c₆/216
    let b := d_int + E.a₁/2
    let X := (Q484.CrystalFull.jetSectionShort E P b).x
    let Y := (Q484.CrystalFull.jetSectionShort E P b).y
    let α := (-A^2*A' + 18*B*B') / (4*(A^3 - 27*B^2))
    let β := (-6*A*B' + 9*A'*B) / (2*(A^3 - 27*B^2))
    Matrix.trace !![α, β; -A*β/12, -α] = 0 ∧
    2*Y*(β*(6*X^2 - A/2)*b - (3*α + 3*β*X)*Y) =
      (12*X^2 - A)*(β*Y*b - 2*β*X^2 - 2*α*X + A*β/3) - A'*X - B' := by
  intro A B b X Y
  have curve := Q484.CrystalFull.jetSection_short_curve E P b hp
  rw [show 2 * (E.c₄ / 24) = E.c₄ / 12 by ring] at curve
  exact n22Horizontal A B A' B' X Y b hΔ curve

end Q484.Crystal
