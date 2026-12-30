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
  rw [← eval₂_eq_eval_map φ z f, eval₂_eq, Finset.mul_sum]
  unfold weightedPolynomialB10
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← eval₂_eq_eval_map, eval₂_monomial, map_mul, map_pow]
  unfold Finsupp.prod
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd := (le_totalDegree hm).trans hr
  change (∑ i ∈ m.support, m i) ≤ r at hd
  unfold Finsupp.sum
  rw [← mul_assoc, mul_assoc (φ (f.coeff m)), ← pow_add, Nat.sub_add_cancel hd]
  ring
end Q484.Quant
