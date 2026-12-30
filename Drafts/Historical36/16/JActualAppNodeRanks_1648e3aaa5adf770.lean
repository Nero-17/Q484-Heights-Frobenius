import Q484.Spectral.Packing
namespace Q484.Spectral
theorem actualNodeRanks29 (I H : Type) [Fintype I] [Fintype H]
    (A r s ρ k : ℕ) (U : ℝ) (hU : 40 ≤ U)
    (hbudget : ρ * ⌈U ^ (500 : ℕ)⌉₊ ≤
      r * Fintype.card I * (packingBound A r s * Fintype.card H))
    (hk : k ≤ ρ) :
    (k : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      (Fintype.card (Fin (packingBound A r s) × H) : ℝ) * (U ^ (500 : ℕ))⁻¹ := by
  have hu : 0 < U := by linarith
  have hpow : 0 < U ^ (500 : ℕ) := pow_pos hu _
  have hnat : k * ⌈U ^ (500 : ℕ)⌉₊ ≤
      Fintype.card (Fin r × I) * Fintype.card (Fin (packingBound A r s) × H) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (Nat.mul_le_mul_right ⌈U ^ (500 : ℕ)⌉₊ hk).trans hbudget
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hpow).2
  refine (mul_le_mul_of_nonneg_left (Nat.le_ceil (U ^ (500 : ℕ))) (Nat.cast_nonneg k)).trans ?_
  exact_mod_cast hnat
#print axioms actualNodeRanks29
end Q484.Spectral
