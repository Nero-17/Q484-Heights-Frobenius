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
    rw [mem_support_iff, weightedPolynomialB16, coeff_sum]
    by_cases hm : m ∈ f.support
    · refine iff_of_true ?_ hm
      rw [Finset.sum_eq_single_of_mem m hm, coeff_monomial, if_pos rfl]
      · exact mul_ne_zero (mem_support_iff.mp hm) (pow_ne_zero _ (by positivity))
      · intro n _ hne
        rw [coeff_monomial, if_neg hne]
    · refine iff_of_false ?_ hm
      intro hn
      apply hn
      apply Finset.sum_eq_zero
      intro n hnf
      rw [coeff_monomial, if_neg (show n ≠ m from fun he => hm (he ▸ hnf))]
  have hd : (weightedPolynomialB16 c r f).totalDegree = f.totalDegree := by
    unfold totalDegree
    rw [h]
  refine ⟨h, ?_, hd, hd.trans_le hr⟩
  intro he
  rw [he, support_zero] at h
  exact hf (support_eq_empty.mp h.symm)
end Q484.N15
