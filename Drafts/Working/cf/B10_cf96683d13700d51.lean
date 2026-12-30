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
  change eval₂Hom φ (fun i => φ c * z i) (weightedPolynomialB10 f r c) = _
  unfold weightedPolynomialB10
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd := (le_totalDegree hm).trans hr
  rw [eval₂Hom_monomial, map_mul, map_pow]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have he : (r - m.sum (fun _ e => e)) + m.sum (fun _ e => e) = r :=
    Nat.sub_add_cancel hd
  have hh := congrArg (fun n : ℕ => φ c ^ n) he
  simp only [pow_add, Finsupp.sum] at hh
  simp only [Finsupp.sum]
  rw [← hh]
  ring

end Q484.Quant
