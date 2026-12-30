import GeoN25FiniteDisk

namespace Q484.Height.GeoN25

theorem sharedRadiusProduct {ι F K : Type*} [Fintype ι] [Field F] [NormedField K]
    (φ : F →+* K) (u : ι → F) (hu : ∀ i, ‖φ (u i)‖ < 1)
    (C : ℝ → ι → ℝ) (full : ι → K) (retained : ℕ → ι → K)
    (tail : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ H i, ‖φ (u i)‖ < ρ →
      ‖full i - retained H i‖ ≤ C ρ i * (‖φ (u i)‖ / ρ) ^ (H + 1)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (∀ i, ‖φ (u i)‖ < ρ) ∧
      ∃ v : F, ‖φ v‖ < ρ ∧ (∀ i, ‖φ (u i)‖ ≤ ‖φ v‖) ∧
      ∃ B : ℝ, 1 ≤ B ∧ (∀ i, ‖full i‖ ≤ B ∧ C ρ i ≤ B) ∧
      ∀ (s : Finset ι) (H : ℕ),
        ‖(∏ i ∈ s, full i) - ∏ i ∈ s, retained H i‖ ≤
          ((s.card : ℝ) * B * (2 * B) ^ s.card) * (‖φ v‖ / ρ) ^ (H + 1) := by
  classical
  have disk (s : Finset ι) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i ∈ s, ‖φ (u i)‖ < ρ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨r, hr, hr1, hs⟩ := ih
      obtain ⟨t, ht, ht1⟩ := exists_between (hu i)
      refine ⟨max t r, hr.trans_le (le_max_right _ _), max_lt ht1 hr1, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact ht.trans_le (le_max_left _ _)
      · exact (hs j h).trans_le (le_max_right _ _)
  obtain ⟨ρ, hp, hρ, h⟩ := disk Finset.univ
  have inside (i : ι) := h i (Finset.mem_univ i)
  exact ⟨ρ, hp, hρ, inside, finiteDiskProduct φ u ρ hp inside (C ρ) full retained
    (fun H i => tail ρ hp hρ H i (inside i))⟩

end Q484.Height.GeoN25
