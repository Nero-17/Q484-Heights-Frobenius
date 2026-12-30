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
  have he : eval z (MvPolynomial.map φ f) = eval z (MvPolynomial.map φ (∑ m ∈ f.support, monomial m (f.coeff m))) := congrArg (fun p => eval z (MvPolynomial.map φ p)) f.as_sum
  rw [he]
  rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_monomial, map_monomial, eval_monomial, eval_monomial, map_mul, map_pow]
  have h := (le_totalDegree hm).trans hr
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change φ (f.coeff m) * φ c ^ (r - m.sum fun _ e => e) *
    (φ c ^ (m.sum fun _ e => e) * _) = _
  calc
    _ = φ c ^ (r - m.sum fun _ e => e) * φ c ^ (m.sum fun _ e => e) *
        (φ (f.coeff m) * ∏ i ∈ m.support, z i ^ m i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel h]
end Q484.Quant
