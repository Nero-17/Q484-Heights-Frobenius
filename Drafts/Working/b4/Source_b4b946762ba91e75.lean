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
  suffices h : eval (fun i => φ c * z i) (MvPolynomial.map φ (scalePolynomialB15 f r c)) = φ c ^ r * eval z (MvPolynomial.map φ f) by
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ hc) hz
  conv_rhs => rw [f.as_sum]
  unfold scalePolynomialB15
  simp only [map_sum, map_monomial, eval_monomial, map_mul, map_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have he := Nat.sub_add_cancel ((le_totalDegree hm).trans hr)
  have hp : (φ c) ^ (r - m.sum fun _ e => e) * (φ c) ^ (m.sum fun _ e => e) = φ c ^ r := by rw [← pow_add, he]
  simp only [Finsupp.sum, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  unfold Finsupp.sum at hp
  rw [← hp]
  ring
end Q484.Quant
