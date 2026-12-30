import Mathlib
namespace Q484.N15
open MvPolynomial
variable {σ : Type*}

noncomputable def weightedPolynomialB04 (c r : ℕ) (f : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ f.support, monomial m (f.coeff m * (c : ℤ) ^ (r - m.sum (fun _ n => n)))


end Q484.N15
namespace Q484.N15
open MvPolynomial

theorem bench15_B04 {σ : Type*} (c r : ℕ) (f : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (weightedPolynomialB04 c r f).coeff m = f.coeff m * (c : ℤ) ^ (r - m.sum (fun _ n => n)) := by

  classical
  unfold weightedPolynomialB04
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
  · simp [MvPolynomial.coeff_monomial]
  · intro n _ hn
    simp [MvPolynomial.coeff_monomial, hn]
  · intro hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

end Q484.N15
