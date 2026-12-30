import GeoN25CommonDisk

namespace Q484.Height.GeoN25

theorem finiteDiskProduct {ι F K : Type*} [Fintype ι] [Field F] [NormedField K]
    (φ : F →+* K) (u : ι → F) (ρ : ℝ) (hp : 0 < ρ)
    (hu : ∀ i, ‖φ (u i)‖ < ρ) (C : ι → ℝ)
    (full : ι → K) (retained : ℕ → ι → K)
    (tail : ∀ H i, ‖full i - retained H i‖ ≤ C i * (‖φ (u i)‖ / ρ) ^ (H + 1)) :
    ∃ v : F, ‖φ v‖ < ρ ∧ (∀ i, ‖φ (u i)‖ ≤ ‖φ v‖) ∧
      ∃ B : ℝ, 1 ≤ B ∧ (∀ i, ‖full i‖ ≤ B ∧ C i ≤ B) ∧
      ∀ (s : Finset ι) (H : ℕ),
        ‖(∏ i ∈ s, full i) - ∏ i ∈ s, retained H i‖ ≤
          ((s.card : ℝ) * B * (2 * B) ^ s.card) * (‖φ v‖ / ρ) ^ (H + 1) := by
  classical
  have peak : ∃ v : F, ‖φ v‖ < ρ ∧ ∀ i, ‖φ (u i)‖ ≤ ‖φ v‖ := by
    by_cases h : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖φ (u i)‖) h
      exact ⟨u j, hu j, fun i => hj i (Finset.mem_univ i)⟩
    · exact ⟨0, by simpa using hp, fun i => (h ⟨i, Finset.mem_univ i⟩).elim⟩
  obtain ⟨v, hv, hmax⟩ := peak
  have envelope (H : ℕ) (i : ι) :
      ‖full i - retained H i‖ ≤ max (C i) 0 * (‖φ v‖ / ρ) ^ (H + 1) := by
    have hr := div_nonneg (norm_nonneg (φ (u i))) hp.le
    exact (tail H i).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ hr (div_le_div_of_nonneg_right (hmax i) hp.le) _)
      (pow_nonneg hr _) (le_max_right _ _))
  obtain ⟨B, hb, _, bounds, result⟩ :=
    commonDiskProduct φ v ρ 1 hv 0 (fun i => max (C i) 0)
      (fun _ => 1) (fun _ => 0) full retained (by simpa using envelope)
  refine ⟨v, hv, hmax, B, hb, fun i => ⟨(bounds i).1, ?_⟩, result⟩
  exact (le_max_left (C i) 0).trans (by simpa using (bounds i).2)

end Q484.Height.GeoN25
