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
  rw [coeff_sum]
  by_cases hm : m ∈ f.support
  · simp [coeff_monomial, hm]
  · have hz : f.coeff m = 0 := by simpa [mem_support_iff] using hm
    simp [coeff_monomial, hm, hz]

end Q484.N15
