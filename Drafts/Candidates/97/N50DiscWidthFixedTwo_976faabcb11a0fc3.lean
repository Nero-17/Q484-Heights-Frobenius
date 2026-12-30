import Q484.Quant.DiscWidth
import Q484.Spectral.Identity

namespace Q484.Quant

theorem n50DiscWidthFixedTwo : ∀ (n m N ℓ stage : ℕ), 0 < n → 2^ℓ ≤ N → n * N^m ≤ 2^(stage/2) → Real.log (Fintype.card (Q484.Spectral.ChainEntries (m*ℓ) (Fintype.card (Q484.Smooth.sliceData n m N ℓ)) (stage^100))) / Real.log 2 ≤ 2 * (stage:ℝ)^101 := by
  intro n m N ℓ stage hn hN hgrid
  obtain ⟨_, hd, _, hentry⟩ := disc_width hn hN hgrid
  rw [Q484.Spectral.log_chainEntries _ _ _ hd, Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left hentry (by positivity : 0 ≤ (stage : ℝ)^100)).trans_eq
    (by rw [show (101 : ℕ) = 100 + 1 from rfl, pow_succ]; ring)

end Q484.Quant
