import Mathlib
namespace Q484.Quant
open MvPolynomial
variable {ι R K : Type*} [CommRing R] [Field K]

noncomputable def weightedPolynomialB10 (f : MvPolynomial ι R) (r : ℕ) (c : R) :
    MvPolynomial ι R :=
  ∑ m ∈ f.support, monomial m (f.coeff m * c ^ (r - m.sum fun _ e => e))


end Q484.Quant
namespace Q484.Quant
open MvPolynomial

theorem bench15_B10 {ι R K : Type*} [CommRing R] [Field K] (φ : R →+* K) (f : MvPolynomial ι R)
    (r : ℕ) (c : R) (z : ι → K) (hr : f.totalDegree ≤ r) :
    eval (fun i => φ c * z i) (MvPolynomial.map φ (weightedPolynomialB10 f r c)) =
      φ c ^ r * eval z (MvPolynomial.map φ f) := by
  classical
  have rhs := congrArg (fun p : MvPolynomial ι R => eval z (MvPolynomial.map φ p)) (support_sum_monomial_coeff f)
  change eval z (MvPolynomial.map φ (∑ m ∈ f.support, monomial m (f.coeff m))) = _ at rhs
  rw [← rhs, weightedPolynomialB10, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  rw [map_monomial, map_monomial, eval_monomial, eval_monomial, map_mul, map_pow]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib]
  have h := (le_totalDegree hm).trans hr
  unfold Finsupp.sum at h
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    _ = φ c ^ (r - ∑ i ∈ m.support, m i) * φ c ^ (∑ i ∈ m.support, m i) *
        (φ (f.coeff m) * ∏ i ∈ m.support, z i ^ m i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel h]
end Q484.Quant
