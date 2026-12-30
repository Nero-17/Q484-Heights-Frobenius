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
    have he : (weightedPolynomialB16 c r f).coeff m = f.coeff m * (c : ℤ) ^ (r - m.sum (fun _ n => n)) := by
      unfold weightedPolynomialB16
      rw [coeff_sum, Finset.sum_eq_single m]
      · rw [coeff_monomial, if_pos rfl]
      · intro b _ hb
        rw [coeff_monomial, if_neg hb]
      · intro hm
        rw [coeff_monomial, if_pos rfl, MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, he]
    exact ⟨fun hne hzero => hne (by rw [hzero, zero_mul]), fun hne => mul_ne_zero hne (pow_ne_zero _ hn)⟩
  have hd : (weightedPolynomialB16 c r f).totalDegree = f.totalDegree := by simp only [totalDegree, h]
  refine ⟨h, ?_, hd, hd.trans_le hr⟩
  intro hz
  rw [hz, support_zero] at h
  apply hf
  ext m
  have hm : m ∉ f.support := by rw [← h]; simp
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp
end Q484.N15
