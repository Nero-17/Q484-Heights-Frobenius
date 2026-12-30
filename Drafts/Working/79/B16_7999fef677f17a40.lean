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
  have cn : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs : (weightedPolynomialB16 c r f).support = f.support := by
    ext m
    rw [mem_support_iff, weightedPolynomialB16, coeff_sum]
    by_cases hm : m ∈ f.support
    · have hn := mem_support_iff.mp hm
      simpa [coeff_monomial, hm] using (mul_ne_zero hn (pow_ne_zero (r - m.sum (fun _ n => n)) cn))
    · simp [coeff_monomial, hm]
  have ht : (weightedPolynomialB16 c r f).totalDegree = f.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [hs]
  refine ⟨hs, ?_, ht, ht.le.trans hr⟩
  intro h
  exact hf (support_eq_empty.mp (hs.symm.trans (support_eq_empty.mpr h)))
end Q484.N15
