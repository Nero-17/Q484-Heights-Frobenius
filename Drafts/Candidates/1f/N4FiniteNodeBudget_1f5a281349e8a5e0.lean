import Q484.Local.GroupRankNormalized
import Q484.Smooth.IdealNorm
open NumberField Q484.Smooth Q484.Local
set_option maxHeartbeats 2000000 in
theorem Q484.Local.n4FiniteNodeBudget :
(∀ {K X Y : Type} [Field K] [NumberField K] [Finite X] [Finite Y] (M : Matrix X Y K),
  ∃ D : Ideal (NumberField.RingOfIntegers K), D ≠ ⊥ ∧
    (∀ J : Ideal (NumberField.RingOfIntegers K), J ≤ D ↔ ∀ i j, IdealClears J (M i j)) ∧
    IsLeast {H : ℝ | ∃ f : NumberField.FinitePlace K → ℝ,
      (∀ v, 0 ≤ f v) ∧
      (∀ (v : NumberField.FinitePlace K) i j, v (M i j) ≤ Real.exp (f v)) ∧
      ∀ s : Finset (NumberField.FinitePlace K),
        (∑ v ∈ s, f v / (Module.finrank ℚ K : ℝ)) ≤ H}
      (normalizedLogNorm D)) →
∀ {K X Y P : Type} [Field K] [NumberField K] [Finite X] [Finite Y]
  (M : P → Matrix X Y K) (H : ℝ) (f : P → FinitePlace K → ℝ) (a : P → ℝ),
  (∀ z, 0 ≤ a z) → (∀ z v, 0 ≤ f z v) →
  (∀ z (v : FinitePlace K) i j, groupRankAbs v (M z i j) ≤ (2 : ℝ) ^ (f z v)) →
  (∀ z (σ : K →ₐ[ℚ] ℂ) i j, Real.logb 2 (max 1 ‖σ (M z i j)‖) ≤ a z) →
  (∀ z (s : Finset (FinitePlace K)),
    (∑ v ∈ s, groupRankDegree v / (Module.finrank ℚ K : ℝ) * f z v) + a z ≤ H) →
  ∃ D : P → Ideal (NumberField.RingOfIntegers K), (∀ z, D z ≠ ⊥) ∧
    (∀ z i j, IdealClears (D z) (M z i j)) ∧
    (∀ z (σ : K →ₐ[ℚ] ℂ) i j, normalizedLogNorm (D z) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (M z i j)‖) ≤ H) ∧
    (∀ z, normalizedLogNorm (D z) / Real.log 2 ≤ H) := by
  classical
  intro minimum K X Y P _ _ _ _ M H f a ha hf hfin harch hsum
  choose D hn hclear hleast using fun z => minimum (M z)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb (z : P) : normalizedLogNorm (D z) / Real.log 2 ≤ H - a z := by
    apply (div_le_iff₀ hlog).mpr
    apply (hleast z).2
    refine ⟨fun v => Real.log 2 * (f z v * groupRankDegree v),
      fun v => mul_nonneg hlog.le (mul_nonneg (hf z v) (groupRankDegree_pos v).le), ?_, ?_⟩
    · intro v i j
      have h := (groupRankNorm_single v _ (groupRankDegree_pos v) (M z i j) (f z v)).mp (hfin z v i j)
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      exact h
    · intro s
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (hsum z s)) hlog.le)
      rw [Finset.sum_mul]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro v _
      ring
  refine ⟨D, hn, fun z => (hclear z (D z)).mp le_rfl, ?_, ?_⟩
  · intro z σ i j
    exact (add_le_add (hb z) (harch z σ i j)).trans (by rw [sub_add_cancel])
  · intro z
    exact (hb z).trans (sub_le_self _ (ha z))
