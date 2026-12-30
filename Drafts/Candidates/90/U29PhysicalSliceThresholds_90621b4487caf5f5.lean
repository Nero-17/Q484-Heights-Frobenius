import Q484.Compression.PhysicalWordDimensionData
import Q484.Smooth.SliceDimension

namespace Q484.Criterion

theorem u29PhysicalSliceThresholds : ∀ (r rows N ℓ stage n : ℕ) (Aux H : Type) [Fintype Aux] [Fintype H] (y : ℝ), Q484.Criterion.PhysicalWordSizes r Aux H rows N ℓ stage y → n = Fintype.card H → 0 < n ∧ 2^ℓ ≤ N := by
  intro r rows N ℓ stage n Aux H _ _ y physical core
  obtain ⟨⟨i, f⟩⟩ := physical.1
  have hsteps : 0 < rows * ℓ := physical.2.2.1
  have hrows : 0 < rows := Nat.pos_of_ne_zero (by
    intro hz
    simp [hz] at hsteps)
  constructor
  · rw [core]
    exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  · by_contra! h
    have hlt := (f ⟨0, hrows⟩).isLt
    have hpos : 0 < N / 2^ℓ := lt_of_le_of_lt (Nat.zero_le _) hlt
    exact (Nat.ne_of_gt hpos) (Nat.div_eq_of_lt h)

end Q484.Criterion
