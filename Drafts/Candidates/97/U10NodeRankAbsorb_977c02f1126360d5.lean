import Q484.MixedFull.CommonRankBudget
import Q484.MixedFull.BoxRank

namespace Q484.Mixed

theorem u10NodeRankAbsorb :
    ∀ {F X I : Type} [Field F] [Fintype X] [DecidableEq X] [Fintype I]
    (proj trim : Matrix X X F) (deleted c s d a₀ a₁ : ℕ) (R δ K₀ : ℝ),
    1 ≤ R →
    (deleted:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*δ →
    ((1-proj).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(c:ℝ)) →
    ((1-trim).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(s:ℝ)) →
    δ + 2*(c:ℝ) + 4*(s:ℝ) ≤ (a₁:ℝ) →
    (2:ℝ)^30*a₀ + 2^30*a₁ ≤ K₀ →
    (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card X ∧
    ∀ b : ℕ, 2*d+b ≤ a₀ →
      (2:ℝ)^30 * ((2*d+(b+a₁) : ℕ):ℝ) ≤ K₀ ∧
      ∀ corrected : Matrix I I ℂ,
        corrected.rank * ⌊R⌋₊^31 ≤ (2*d+b+a₁) * Fintype.card X →
        corrected.rank * ⌊R⌋₊^31 ≤ (2*d+(b+a₁)) * Fintype.card X ∧
        (corrected.rank:ℝ) ≤ K₀ * (R^30)⁻¹ * Fintype.card X := by
  intro F X I _ _ _ _ proj trim deleted c s d a₀ a₁ R δ K₀ hs hdel hp ht hb hK
  have hR : 0 < R := zero_lt_one.trans_le hs
  have haux : δ + 2*(c:ℝ) ≤ ((δ + 2*(c:ℝ))/R)*R :=
    le_of_eq (div_mul_cancel₀ _ hR.ne').symm
  refine ⟨(commonRankBudget hR hdel hp ht hb haux).1, ?_⟩
  intro b hcount
  have hc : (2:ℝ)^30 * ((2*d+(b+a₁) : ℕ):ℝ) ≤ K₀ := by
    rw [← Nat.add_assoc, Nat.cast_add, mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hcount) (by positivity : (0:ℝ) ≤ 2^30)) le_rfl).trans hK
  refine ⟨hc, ?_⟩
  intro corrected hrank
  rw [Nat.add_assoc (2*d) b a₁] at hrank
  exact ⟨hrank, box_rank_decay hs hrank hc⟩

end Q484.Mixed
