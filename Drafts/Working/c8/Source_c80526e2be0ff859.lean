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
  have hc' : (c : ℤ) ≠ 0 := by positivity
  have hs : (weightedPolynomialB16 c r f).support = f.support := by
    ext m
    rw [mem_support_iff]
    unfold weightedPolynomialB16
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    by_cases hm : m ∈ f.support
    · rw [if_pos hm]
      exact iff_of_true (mul_ne_zero (mem_support_iff.mp hm) (pow_ne_zero _ hc')) hm
    · simp [hm]
  have ht : (weightedPolynomialB16 c r f).totalDegree = f.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [hs]
  refine ⟨hs, ?_, ht, ht.le.trans hr⟩
  intro h
  rw [h, support_zero] at hs
  exact hf (by ext m; exact (notMem_support_iff.mp (by rw [← hs]; simp) : f.coeff m = 0) |>.trans (by simp))

end Q484.N15
