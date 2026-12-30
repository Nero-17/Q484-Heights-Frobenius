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
  rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map, eval₂_eq φ z f, Finset.mul_sum]
  change eval₂Hom φ _ (weightedPolynomialB10 f r c) = _
  unfold weightedPolynomialB10
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdeg := (le_totalDegree hd).trans hr
  rw [eval₂Hom_monomial, map_mul, map_pow]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow : φ c ^ (r - d.sum (fun _ e => e)) * φ c ^ (d.sum (fun _ e => e)) = φ c ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  unfold Finsupp.sum at hpow
  calc
    _ = φ (f.coeff d) * (φ c ^ (r - d.sum (fun _ e => e)) * φ c ^ (d.sum (fun _ e => e))) * (∏ i ∈ d.support, z i ^ d i) := by unfold Finsupp.sum; ring
    _ = _ := by unfold Finsupp.sum; rw [hpow]; ring

end Q484.Quant
