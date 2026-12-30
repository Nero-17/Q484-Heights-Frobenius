import Mathlib

namespace Q484.Height.GeoN28

theorem powerScale {K : Type*} [NormedField K] [CharZero K]
    (p : ℕ) (prime : p.Prime) (hp : ‖(p : K)‖ < 1)
    (a : K) (c : Fin 5 → K) (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, (p : K) ^ n ≠ 0 ∧ ‖(p : K) ^ n‖ < r ∧
      (∀ i, ‖(p : K) ^ n * c i‖ ≤ 1) ∧
      ∀ t : K, ‖t - a‖ < ‖(p : K) ^ n‖ →
        ∃ u : K, ‖u‖ < 1 ∧ t = a + (p : K) ^ n * u ∧
          ‖t - a‖ < r ∧ ∀ i, (t - a) * c i = u * ((p : K) ^ n * c i) := by
  let B : ℝ := 1 + ∑ i, ‖c i‖
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hr (inv_pos.mpr hB)) hp
  rw [← norm_pow] at hn
  have nz : (p : K) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr prime.ne_zero)
  refine ⟨n, nz, (lt_min_iff.mp hn).1, ?_, ?_⟩
  · intro i
    have hi : ‖c i‖ ≤ B :=
      (Finset.single_le_sum (f := fun j => ‖c j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans
      ((lt_div_iff₀ hB).mp (by simpa only [one_div] using (lt_min_iff.mp hn).2)).le
  · intro t ht
    refine ⟨(t - a) / (p : K) ^ n, ?_, ?_, ht.trans (lt_min_iff.mp hn).1, ?_⟩
    · rw [norm_div]
      exact (div_lt_one (norm_pos_iff.mpr nz)).mpr ht
    · rw [mul_comm, div_mul_cancel₀ _ nz]
      ring
    · intro i
      rw [← mul_assoc, div_mul_cancel₀ _ nz]

end Q484.Height.GeoN28
