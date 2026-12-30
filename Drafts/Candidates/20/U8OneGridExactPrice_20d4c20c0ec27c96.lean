import U8ReceivingPrimeFees
namespace Q484.Local
open NumberField IsDedekindDomain
open scoped NumberField Classical
theorem u8OneGridExactPrice : (open NumberField Q484.Local in open scoped NumberField Classical in
∀ {F : Type} [Field F] [NumberField F]
    (recv : Finset (FinitePlace F))
    (primes : Finset (Ideal (𝓞 ℚ)))
    (hmax : ∀ p ∈ primes, p.IsMaximal)
    (hne : ∀ p ∈ primes, p ≠ ⊥)
    (cover : ∀ v ∈ recv, v.maximalIdeal.asIdeal.under (𝓞 ℚ) ∈ primes)
    (cap : Ideal (𝓞 ℚ) → ℝ) (nonneg : ∀ p ∈ primes, 0 ≤ cap p)
    (rate : FinitePlace F → ℝ)
    (hr : ∀ v ∈ recv, 0 ≤ rate v)
    (hle : ∀ v ∈ recv, rate v ≤ cap (v.maximalIdeal.asIdeal.under (𝓞 ℚ)))
    (arch : InfinitePlace F → ℝ) (A : ℝ)
    (ha : ∀ w, 0 ≤ arch w) (haA : ∀ w, arch w ≤ A)
    (base : FinitePlace F → ℝ) (H : ℝ) (hb : ∀ v, 0 ≤ base v)
    (cost : ∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * base v) ≤ H),
    let bound := fun v => if v ∈ recv then rate v else base v
    (∀ v, 0 ≤ bound v) ∧
    (∀ v ∈ recv, bound v = rate v) ∧
    (∀ v ∉ recv, bound v = base v) ∧
    (∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * bound v) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) / Module.finrank ℚ F * arch w) ≤
          H + (∑ p ∈ primes, cap p) + A)) := by
  classical
  intro F _ _ recv primes hmax hne cover cap nonneg rate hr hle arch A ha haA base H hb cost bound
  obtain ⟨_, _, _, _, total⟩ :=
    u8ReceivingPrimeFees recv primes hmax hne cover cap nonneg rate hr hle arch A ha haA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ recv
    · simpa only [bound, if_pos hv] using hr v hv
    · simpa only [bound, if_neg hv] using hb v
  · intro v hv
    exact if_pos hv
  · intro v hv
    exact if_neg hv
  · intro s
    refine le_trans (add_le_add ?_ le_rfl) (total base H cost s)
    apply Finset.sum_le_sum
    intro v _
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (groupRankDegree_pos v).le (Nat.cast_nonneg _))
    by_cases hv : v ∈ recv
    · simp only [bound, if_pos hv]
      exact le_add_of_nonneg_left (hb v)
    · simp only [bound, if_neg hv, add_zero, le_refl]
end Q484.Local
