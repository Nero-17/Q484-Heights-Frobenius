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
  have h : (weightedPolynomialB16 c r f).support = f.support := by
    ext m
    have hn : (c : ℤ) ≠ 0 := by positivity
    by_cases hm : m ∈ f.support
    · have hf' := MvPolynomial.mem_support_iff.mp hm
      simp [weightedPolynomialB16, MvPolynomial.mem_support_iff, coeff_sum, coeff_monomial, hf', hn, hm]
    · have hf' : f.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      simp [weightedPolynomialB16, MvPolynomial.mem_support_iff, coeff_sum, coeff_monomial, hf', hm]
  have hd : (weightedPolynomialB16 c r f).totalDegree = f.totalDegree := by rw [totalDegree, totalDegree, h]
  refine ⟨h, ?_, hd, hd.trans_le hr⟩
  intro hz
  rw [hz, support_zero] at h
  exact hf (by ext m; exact MvPolynomial.notMem_support_iff.mp (by rw [← h]; simp) |>.trans (by simp))
end Q484.N15
