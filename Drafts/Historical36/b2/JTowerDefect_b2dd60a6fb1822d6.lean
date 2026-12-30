import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split

theorem towerTerminalRankDefect {I F : Type} [Fintype I] [Field F]
    (M : ℕ → Matrix I I F) (R : ℝ) (hr : 8 ≤ R)
    (c s : ℕ → ℕ) (n : ℕ)
    (step : ∀ k < n, ((M (k+1) - M k).rank : ℝ) * R^31 ≤
      (Fintype.card I : ℝ) * (1 + 2*(c k : ℝ) + 2*(s k : ℝ))) :
    ((M n - M 0).rank : ℝ) * R^31 ≤
      (Fintype.card I : ℝ) *
        ∑ k ∈ Finset.range n, (1 + 2*(c k : ℝ) + 2*(s k : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Matrix.rank_add_le (M n - M 0) (M (n+1) - M n)
    rw [show M n - M 0 + (M (n+1) - M n) = M (n+1) - M 0 by abel] at h
    have hc : ((M (n+1) - M 0).rank : ℝ) ≤
        ((M n - M 0).rank : ℝ) + ((M (n+1) - M n).rank : ℝ) := by
      exact_mod_cast h
    rw [Finset.sum_range_succ, mul_add]
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith : 0 ≤ R) 31)).trans ?_
    rw [add_mul]
    exact add_le_add (ih fun k hk => step k (Nat.lt_succ_of_lt hk))
      (step n (Nat.lt_succ_self n))

end Q484.CompareFull.Split
