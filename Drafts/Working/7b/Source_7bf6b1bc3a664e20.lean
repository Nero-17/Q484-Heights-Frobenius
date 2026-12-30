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
  unfold weightedPolynomialB10
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_monomial, map_monomial, eval_monomial, eval_monomial, map_mul, map_pow]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  have h : (∑ i ∈ m.support, m i) ≤ r := (le_totalDegree hm).trans hr
  have hp : φ c ^ (r - ∑ i ∈ m.support, m i) * φ c ^ (∑ i ∈ m.support, m i) = φ c ^ r := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [← hp]
  ring
end Q484.Quant
