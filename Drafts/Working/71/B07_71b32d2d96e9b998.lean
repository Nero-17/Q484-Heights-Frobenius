import Mathlib

namespace Q484.Mixed

theorem bench15_B07 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by
  classical
  have hex : ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) := by
    obtain ⟨x, hx, hne⟩ := nonzero
    obtain ⟨n, hn⟩ := integral x hx
    have hn0 : n ≠ 0 := by
      intro h
      simp [h] at hn
      exact hne hn
    rcases lt_or_gt_of_ne hn0 with h | h
    · refine ⟨(-n).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, hn, ← Int.cast_neg]
      exact_mod_cast (show -n = ((-n).toNat : ℤ) by omega)
    · refine ⟨n.toNat, by omega, x, hx, ?_⟩
      rw [hn]
      exact_mod_cast (show n = (n.toNat : ℤ) by omega)
  let g := Nat.find hex
  obtain ⟨hg, v, hv, hvv⟩ := Nat.find_spec hex
  change 0 < g at hg
  change Φ v = (g : ℝ) at hvv
  refine ⟨g, hg, v, hv, hvv, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := integral x hx
  have hy := L.sub_mem hx (L.smul_mem (n / (g : ℤ)) hv)
  have he : Φ (x - (n / (g : ℤ)) • v) = ((n % (g : ℤ) : ℤ) : ℝ) := by
    rw [map_sub, map_zsmul, zsmul_eq_mul, hn, hvv, Int.emod_def]
    push_cast
    ring
  have hpos : (0 : ℤ) < g := by exact_mod_cast hg
  have h0 := Int.emod_nonneg n hpos.ne'
  have h1 := Int.emod_lt_of_pos n hpos
  have hz : n % (g : ℤ) = 0 := by
    by_contra h
    have hmin : g ≤ (n % (g : ℤ)).toNat := by
      apply Nat.find_min' hex
      refine ⟨by omega, _, hy, ?_⟩
      rw [he]
      exact_mod_cast (show n % (g : ℤ) = ((n % (g : ℤ)).toNat : ℤ) by omega)
    omega
  exact ⟨_, hy, by rw [he, hz, Int.cast_zero], n / (g : ℤ), (sub_add_cancel _ _).symm⟩

end Q484.Mixed
