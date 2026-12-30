import Mathlib

namespace Q484.Quant

theorem ft15DegreeBox {ι F : Type} [Fintype ι] [Field F]
    (Z : MvPolynomial ι F) (k : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hdeg : Z.totalDegree ≤ k)
    (hcoeff : ∀ (φ : F →+* ℂ) (m : ι →₀ ℕ), ‖φ (Z.coeff m)‖ ≤ H ^ k) :
    ∀ φ : F →+* ℂ, (∑ m ∈ Z.support, ‖φ (Z.coeff m)‖) ≤
      ((k : ℝ) + 1) ^ Fintype.card ι * H ^ k := by
  classical
  let box : ↥Z.support → ι → Fin (k + 1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le
      (MvPolynomial.degreeOf_le_iff.mp
        ((MvPolynomial.degreeOf_le_totalDegree Z i).trans hdeg) m.val m.property)⟩
  have hinj : Function.Injective box := by
    intro a b hab
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun hab i)
  have hcard : Z.support.card ≤ (k + 1) ^ Fintype.card ι := by
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective box hinj
  intro φ
  calc
    _ ≤ ∑ _m ∈ Z.support, H ^ k := Finset.sum_le_sum fun m _ => hcoeff φ m
    _ = (Z.support.card : ℝ) * H ^ k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hH k)

end Q484.Quant
