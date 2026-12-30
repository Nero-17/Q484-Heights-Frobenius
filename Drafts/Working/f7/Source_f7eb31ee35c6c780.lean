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
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hd : (∑ i ∈ m.support, m i) ≤ r := (le_totalDegree hm).trans hr
  rw [map_monomial, eval_monomial, map_mul, map_pow]
  unfold Finsupp.prod Finsupp.sum
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow : φ c ^ (r - ∑ i ∈ m.support, m i) * φ c ^ (∑ i ∈ m.support, m i) = φ c ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  calc
    _ = (φ c ^ (r - ∑ i ∈ m.support, m i) * φ c ^ (∑ i ∈ m.support, m i)) * (φ (f.coeff m) * ∏ i ∈ m.support, z i ^ m i) := by ring
    _ = _ := by rw [hpow]
end Q484.Quant
