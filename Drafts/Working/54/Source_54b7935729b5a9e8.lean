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
  conv_rhs => arg 2; arg 1; arg 1; rw [MvPolynomial.as_sum f]
  unfold weightedPolynomialB10
  rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have h := (le_totalDegree hm).trans hr
  rw [map_monomial, map_monomial, eval_monomial, eval_monomial, map_mul, map_pow]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hp : φ c ^ (r - m.sum fun _ e => e) * φ c ^ (m.sum fun _ e => e) = φ c ^ r := by
    rw [← pow_add, Nat.sub_add_cancel h]
  change φ (f.coeff m) * φ c ^ (r - m.sum fun _ e => e) * (φ c ^ (m.sum fun _ e => e) * _) = _
  rw [← mul_assoc, mul_assoc (φ (f.coeff m)), hp]
  ring
end Q484.Quant
