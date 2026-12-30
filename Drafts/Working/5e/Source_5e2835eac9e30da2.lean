import Mathlib
namespace Q484.N15
open MvPolynomial
variable {σ : Type*}
noncomputable def weightedPolynomialB16 (c r : ℕ) (f : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ f.support, monomial m (f.coeff m * (c : ℤ) ^ (r - m.sum (fun _ n => n)))

end Q484.N15
namespace Q484.N15
open MvPolynomial

theorem bench17_B16 {σ : Type*} {c r : ℕ} (hc : 0 < c) (f : MvPolynomial σ ℤ)
    (hf : f ≠ 0) (hr : f.totalDegree ≤ r) :
    (weightedPolynomialB16 c r f).support = f.support ∧ weightedPolynomialB16 c r f ≠ 0 ∧
    (weightedPolynomialB16 c r f).totalDegree = f.totalDegree ∧ (weightedPolynomialB16 c r f).totalDegree ≤ r := by

  classical
  have hp : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs : (weightedPolynomialB16 c r f).support = f.support := by
    ext m
    rw [mem_support_iff, weightedPolynomialB16, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    by_cases h : m ∈ f.support
    · rw [if_pos h]
      exact iff_of_true (mul_ne_zero (mem_support_iff.mp h) (pow_ne_zero _ hp)) h
    · simp [h]
  have hd : (weightedPolynomialB16 c r f).totalDegree = f.totalDegree := by
    unfold totalDegree
    rw [hs]
  refine ⟨hs, ?_, hd, hd.le.trans hr⟩
  rw [← MvPolynomial.support_nonempty, hs]
  exact MvPolynomial.support_nonempty.mpr hf
end Q484.N15
