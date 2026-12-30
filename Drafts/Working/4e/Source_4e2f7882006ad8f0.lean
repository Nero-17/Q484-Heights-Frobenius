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
  have H : eval (fun i => φ c * z i) (MvPolynomial.map φ (scalePolynomialB15 f r c)) = φ c ^ r * eval z (MvPolynomial.map φ f) := by
    unfold scalePolynomialB15
    conv => rhs; rw [f.as_sum]
    rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have h := (MvPolynomial.le_totalDegree hm).trans hr
    rw [map_monomial, map_monomial, eval_monomial, eval_monomial, map_mul, map_pow]
    unfold Finsupp.prod Finsupp.sum at *
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    have he := congrArg (fun n : ℕ => φ c ^ n) (Nat.sub_add_cancel h)
    dsimp only at he
    rw [pow_add] at he
    rw [← he]
    ring
  rw [H]
  exact mul_ne_zero (pow_ne_zero _ hc) hz
end Q484.Quant
