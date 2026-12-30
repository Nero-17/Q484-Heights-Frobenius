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
  have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs : (weightedPolynomialB16 c r f).support = f.support := by
    ext m
    rw [mem_support_iff, weightedPolynomialB16, coeff_sum]
    by_cases h : m ∈ f.support
    · rw [Finset.sum_eq_single_of_mem m h (by intro n _ hn; simp [coeff_monomial, hn])]
      simp [coeff_monomial, h, mem_support_iff.mp h, hc']
    · rw [Finset.sum_eq_zero (by intro n hn; have hne : n ≠ m := (fun he => h (he ▸ hn)); simp [coeff_monomial, hne])]
      simp [h]
  have ht : (weightedPolynomialB16 c r f).totalDegree = f.totalDegree := by rw [totalDegree_eq, totalDegree_eq, hs]
  refine ⟨hs, ?_, ht, ht.le.trans hr⟩
  intro h
  rw [h, support_zero] at hs
  apply hf
  rw [f.as_sum, ← hs, Finset.sum_empty]
end Q484.N15
