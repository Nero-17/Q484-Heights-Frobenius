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
  rw [eval_map, eval₂_eq] at hz
  suffices h : eval (fun i => φ c * z i) (MvPolynomial.map φ (scalePolynomialB15 f r c)) =
      φ c ^ r * (∑ m ∈ f.support, φ (f.coeff m) * ∏ i ∈ m.support, z i ^ m i) by
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ hc) hz
  unfold scalePolynomialB15
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_map, eval₂_monomial, map_mul, map_pow]
  have hdeg : (∑ i ∈ m.support, m i) ≤ r := (le_totalDegree hm).trans hr
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show φ c ^ r = φ c ^ (r - ∑ i ∈ m.support, m i) * φ c ^ (∑ i ∈ m.support, m i) by
    rw [← pow_add, Nat.sub_add_cancel hdeg]]
  ring
end Q484.Quant
