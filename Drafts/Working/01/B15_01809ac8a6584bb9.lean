import Mathlib
namespace Q484.Quant
open MvPolynomial
variable {ι R K : Type*} [CommRing R] [Field K]
noncomputable def scalePolynomialB15 (f : MvPolynomial ι R) (r : ℕ) (c : R) :
    MvPolynomial ι R :=
  ∑ m ∈ f.support, monomial m (f.coeff m * c ^ (r - m.sum fun _ e => e))

end Q484.Quant
namespace Q484.Quant
open MvPolynomial

theorem bench17_B15 {ι R K : Type*} [CommRing R] [Field K] (φ : R →+* K) (f : MvPolynomial ι R)
    (r : ℕ) (c : R) (z : ι → K) (hr : f.totalDegree ≤ r)
    (hc : φ c ≠ 0) (hz : eval z (MvPolynomial.map φ f) ≠ 0) :
    eval (fun i => φ c * z i) (MvPolynomial.map φ (scalePolynomialB15 f r c)) ≠ 0 := by
  classical
  have he : eval (fun i => φ c * z i) (MvPolynomial.map φ (scalePolynomialB15 f r c)) =
      φ c ^ r * eval z (MvPolynomial.map φ f) := by
    have hsum := congrArg (fun p => eval z (MvPolynomial.map φ p)) f.as_sum
    dsimp only at hsum
    rw [hsum, scalePolynomialB15, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hle := (MvPolynomial.le_totalDegree hm).trans hr
    rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, eval_monomial, eval_monomial, map_mul, map_pow]
    simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    unfold Finsupp.sum at hle
    have hp := (pow_add (φ c) (r - ∑ i ∈ m.support, m i) (∑ i ∈ m.support, m i)).symm
    rw [Nat.sub_add_cancel hle] at hp
    calc
      _ = ((φ c) ^ (r - ∑ i ∈ m.support, m i) * (φ c) ^ (∑ i ∈ m.support, m i)) *
          (φ (f.coeff m) * ∏ i ∈ m.support, z i ^ m i) := by ring
      _ = _ := by rw [hp]
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hc) hz
end Q484.Quant
