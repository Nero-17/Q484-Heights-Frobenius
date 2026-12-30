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
  · simp
  · intro b _ h
    simp [MvPolynomial.coeff_monomial, h, Ne.symm h]
  · intro h
    have hz : f.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using h
    simp [hz]

end Q484.N15
