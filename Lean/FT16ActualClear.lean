import Q484.Quant.Height

namespace Q484.Quant
open MvPolynomial

theorem ft16ActualClear {ι K : Type} [Field K] [CharZero K]
    (f : MvPolynomial ι K) {d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) :
    ∃ (p : (ι →₀ ℕ) → Polynomial ℤ) (a : (ι →₀ ℕ) → ℕ) (D : ℕ),
      (∀ m ∈ f.support, Irreducible (p m) ∧ (p m).natDegree ≤ d ∧
        Polynomial.aeval (f.coeff m) (p m) = 0 ∧ 0 < a m ∧
        (p m).leadingCoeff = (a m : ℤ)) ∧
      D = ∏ m ∈ f.support, a m ∧ D ≠ 0 ∧
      (D : ℝ) ≤ H ^ (d * f.support.card) ∧
      (∀ m, IsIntegral ℤ ((C (D : K) * f).coeff m)) ∧
      ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ),
        IsNonarchimedean v → v (D : F) ≤ 1 := by
  classical
  unfold WeilHeightLE at hw
  choose! p a t hp using hw
  refine ⟨p, a, ∏ m ∈ f.support, a m, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hir, hd, ha, hl, hz, _, _⟩ := hp m hm
    exact ⟨hir, hd, hz, ha, hl⟩
  · exact Finset.prod_ne_zero_iff.mpr fun m hm => (hp m hm).2.2.1.ne'
  · rw [Nat.cast_prod, pow_mul]
    have hb : ∀ m ∈ f.support, (a m : ℝ) ≤ H ^ d := by
      intro m hm
      obtain ⟨_, hd, _, _, _, _, h⟩ := hp m hm
      have ht : 1 ≤ ∏ z ∈ t m, max ‖z‖ 1 :=
        Finset.one_le_prod₀ fun _ _ => le_max_right _ _
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) ht).trans
        (h.trans (pow_le_pow_right₀ hH hd))
    simpa using Finset.prod_le_prod₀ (s := f.support) (f := fun m => (a m : ℝ))
      (g := fun _ => H ^ d) (fun _ _ => Nat.cast_nonneg _) hb
  · intro m
    rw [coeff_C_mul]
    by_cases hm : m ∈ f.support
    · obtain ⟨_, _, _, hl, hz, _, _⟩ := hp m hm
      have hi : IsIntegral ℤ ((a m : K) * f.coeff m) := by
        simpa [hl, Algebra.smul_def] using
          isIntegral_leadingCoeff_smul (p m) (f.coeff m) hz
      obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a hm
      have hbi : IsIntegral ℤ (b : K) := by
        simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (b : ℤ)))
      rw [hb, Nat.cast_mul, mul_comm (a m : K), mul_assoc]
      exact hbi.mul hi
    · have hz : f.coeff m = 0 := by simpa [mem_support_iff] using hm
      rw [hz, mul_zero]
      exact isIntegral_zero
  · intro F inst v hv
    exact hv.apply_natCast_le_one (by simp) (map_one v)

end Q484.Quant
