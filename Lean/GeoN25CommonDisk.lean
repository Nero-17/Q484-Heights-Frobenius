import GeoN25TransportBound

namespace Q484.Height.GeoN25

theorem commonDiskProduct {ι F K : Type*} [Fintype ι] [Field F] [NormedField K]
    (φ : F →+* K) (u : F) (ρ δ : ℝ) (hu : ‖φ u‖ < ρ)
    (J : ℕ) (M A : ι → ℝ) (degree : ι → ℕ)
    (full : ι → K) (retained : ℕ → ι → K)
    (tail : ∀ H i, ‖full i - retained H i‖ ≤
      M i * A i ^ degree i / δ ^ J * (‖φ u‖ / ρ) ^ (H + 1)) :
    ∃ B : ℝ, 1 ≤ B ∧ B = 1 + ∑ i, max ‖full i‖ (M i * A i ^ degree i / δ ^ J) ∧
      (∀ i, ‖full i‖ ≤ B ∧ M i * A i ^ degree i / δ ^ J ≤ B) ∧
      ∀ (s : Finset ι) (H : ℕ),
        ‖(∏ i ∈ s, full i) - ∏ i ∈ s, retained H i‖ ≤
          ((s.card : ℝ) * B * (2 * B) ^ s.card) * (‖φ u‖ / ρ) ^ (H + 1) := by
  classical
  let weight (i : ι) := max ‖full i‖ (M i * A i ^ degree i / δ ^ J)
  have hw (i : ι) : 0 ≤ weight i := (norm_nonneg _).trans (le_max_left _ _)
  have hB : 1 ≤ 1 + ∑ i, weight i :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hw i)
  have hb (i : ι) : weight i ≤ 1 + ∑ j, weight j :=
    (Finset.single_le_sum (f := weight) (fun j _ => hw j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hf (i : ι) : ‖full i‖ ≤ 1 + ∑ j, weight j := (le_max_left _ _).trans (hb i)
  have ht (i : ι) : M i * A i ^ degree i / δ ^ J ≤ 1 + ∑ j, weight j :=
    (le_max_right _ _).trans (hb i)
  have hp : 0 < ρ := (norm_nonneg _).trans_lt hu
  have hr : 0 ≤ ‖φ u‖ / ρ := div_nonneg (norm_nonneg _) hp.le
  refine ⟨_, hB, rfl, fun i => ⟨hf i, ht i⟩, ?_⟩
  exact transportProduct full retained _ _ hB hr ((div_lt_one hp).mpr hu) hf
    (fun H i => (tail H i).trans (mul_le_mul_of_nonneg_right (ht i) (pow_nonneg hr _)))

end Q484.Height.GeoN25
