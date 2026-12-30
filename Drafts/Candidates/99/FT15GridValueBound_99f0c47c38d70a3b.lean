import Mathlib

namespace Q484.Tensor
open MvPolynomial

theorem ft15GridValueBound {ι : Type} [Fintype ι] [DecidableEq ι]
    (n r : ℕ) (hn : 0 < n) (hι : Fintype.card ι = n) (hr : 2 ≤ r)
    (f : MvPolynomial ι ℤ) (hf : f ≠ 0) (hdeg : f.totalDegree ≤ r)
    (H : ℝ) (hH : 2 ≤ H)
    (hc : ∀ d ∈ f.support, |(f.coeff d : ℝ)| ≤ H)
    (hmax : ∃ d ∈ f.support, |(f.coeff d : ℝ)| = H)
    (a : ι → ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (r : ℤ))
    (hne : eval a f ≠ 0) :
    (1 : ℝ) ≤ |(eval a f : ℝ)| ∧
    |(eval a f : ℝ)| ≤ ((n + r).choose r : ℝ) * (r : ℝ)^r * H ∧
    aeval (fun i => (a i : ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) f) =
      (eval a f : ℚ) := by
  classical
  have deg (d : ι →₀ ℕ) (hd : d ∈ f.support) : ∑ i, d i ≤ r := by
    have eq : (∑ i ∈ d.support, d i) = ∑ i, d i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
    rw [← eq]
    exact (MvPolynomial.le_totalDegree hd).trans hdeg
  let pad : (ι →₀ ℕ) → (Option ι →₀ ℕ) := fun d =>
    Finsupp.equivFunOnFinite.symm (fun i => Option.elim i (r - ∑ j, d j) d)
  have hs : f.support.card ≤ (n + r).choose r := by
    have hsub : f.support.image pad ⊆ (Finset.univ : Finset (Option ι)).finsuppAntidiag r := by
      intro z hz
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩
      rw [Fintype.sum_option]
      simpa [pad, Option.elim, add_comm] using Nat.sub_add_cancel (deg d hd)
    have hinj : Function.Injective pad := by
      intro d e h
      ext i
      simpa [pad, Option.elim] using DFunLike.congr_fun h (some i)
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_finsuppAntidiag_nat_eq_choose,
      Finset.card_univ, Fintype.card_option, hι, show n + 1 + r - 1 = n + r by omega] at h
    exact h
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hH' : 0 ≤ H := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h : (1 : ℤ) ≤ |eval a f| := by
      have := abs_pos.mpr hne
      omega
    exact_mod_cast h
  · rw [MvPolynomial.eval_eq']
    push_cast
    calc
      _ ≤ ∑ d ∈ f.support, |(f.coeff d : ℝ) * ∏ i, (a i : ℝ) ^ d i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ f.support, H * (r : ℝ)^r := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul (hc d hd) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hH'
        calc
          _ ≤ ∏ i, (r : ℝ)^d i := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
            rw [abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ a i by exact_mod_cast (ha i).1)]
            exact pow_le_pow_left₀ (by exact_mod_cast (ha i).1) (by exact_mod_cast (ha i).2) _
          _ ≤ (r : ℝ)^r := by
            rw [Finset.prod_pow_eq_pow_sum]
            exact pow_le_pow_right₀ hr' (deg d hd)
      _ = (f.support.card : ℝ) * (H * (r : ℝ)^r) := by simp
      _ ≤ ((n + r).choose r : ℝ) * (H * (r : ℝ)^r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
      _ = _ := by ring
  · rw [MvPolynomial.aeval_eq_eval]
    simpa [Function.comp_def] using (MvPolynomial.map_eval (Int.castRingHom ℚ) a f).symm

#print axioms ft15GridValueBound
end Q484.Tensor
