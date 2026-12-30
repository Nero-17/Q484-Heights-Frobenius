import Mathlib
namespace Q484.Height
open MvPolynomial
variable {K : Type} [Field K] [CharZero K]
noncomputable def coordinateFieldB17 (g₂ : K) : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  (X 1 : MvPolynomial (Fin 3) K) • pderiv 0 +
    (6 * X 0 ^ 2 - C (g₂ / 2) : MvPolynomial (Fin 3) K) • pderiv 1 +
    (X 0 : MvPolynomial (Fin 3) K) • pderiv 2

end Q484.Height
namespace Q484.Height
open MvPolynomial

theorem bench17_B17 {K : Type} [Field K] [CharZero K] (g₂ : K) :
    coordinateFieldB17 g₂ (X 0) = X 1 ∧
    coordinateFieldB17 g₂ (X 1) = 6 * X 0 ^ 2 - C (g₂ / 2) ∧
    coordinateFieldB17 g₂ (X 2) = X 0 ∧
    ∀ P Q, coordinateFieldB17 g₂ (P * Q) = P * coordinateFieldB17 g₂ Q + Q * coordinateFieldB17 g₂ P := by

  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [coordinateFieldB17, pderiv_X, Pi.single_apply, smul_eq_mul]
  · norm_num [coordinateFieldB17, pderiv_X, Pi.single_apply, smul_eq_mul]
  · norm_num [coordinateFieldB17, pderiv_X, Pi.single_apply, smul_eq_mul]
  · intro P Q
    simpa only [smul_eq_mul] using (coordinateFieldB17 g₂).leibniz P Q
end Q484.Height
