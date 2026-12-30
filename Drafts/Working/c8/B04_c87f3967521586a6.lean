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
  · rw [Finset.sum_eq_single_of_mem m hm]
    · simp [coeff_monomial]
    · intro b _ hb
      simp [coeff_monomial, hb, Ne.symm hb]
  · have hz : f.coeff m = 0 := by simpa [mem_support_iff] using hm
    rw [hz, zero_mul]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b ≠ m := by rintro rfl; exact hm hb
    simp [coeff_monomial, hne, Ne.symm hne]

end Q484.N15
