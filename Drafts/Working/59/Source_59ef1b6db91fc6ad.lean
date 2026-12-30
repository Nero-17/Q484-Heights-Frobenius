import Mathlib

namespace Q484.Mixed

theorem bench15_B07 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by
  classical
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ v ∈ L, Φ v = (n : ℝ)
  have hP : ∃ n, P n := by
    obtain ⟨x, hx, hn⟩ := nonzero
    obtain ⟨m, hm⟩ := integral x hx
    have hm0 : m ≠ 0 := by intro h; simp [hm, h] at hn
    rcases lt_or_gt_of_ne hm0 with h | h
    · refine ⟨(-m).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, hm, ← Int.cast_neg]
      exact_mod_cast (show -m = ((-m).toNat : ℤ) by omega)
    · refine ⟨m.toNat, by omega, x, hx, ?_⟩
      rw [hm]
      exact_mod_cast (show m = (m.toNat : ℤ) by omega)
  let g := Nat.find hP
  obtain ⟨hg, v, hv, hvp⟩ : P g := Nat.find_spec hP
  refine ⟨g, hg, v, hv, hvp, ?_⟩
  intro x hx
  obtain ⟨m, hm⟩ := integral x hx
  let k := m / (g : ℤ)
  have hy := L.sub_mem hx (L.smul_mem k hv)
  have he : Φ (x - k • v) = ((m % (g : ℤ) : ℤ) : ℝ) := by
    rw [map_sub, map_zsmul, zsmul_eq_mul, hm, hvp, Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    unfold k
    ring
  have h0 := Int.emod_nonneg m (show (g : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < g by omega)
  have hz : m % (g : ℤ) = 0 := by
    by_contra h
    have hp : P (m % (g : ℤ)).toNat := by
      refine ⟨by omega, _, hy, ?_⟩
      rw [he]
      exact_mod_cast (Int.toNat_of_nonneg h0).symm
    have hmin : g ≤ (m % (g : ℤ)).toNat := le_of_not_gt (fun hlt => Nat.find_min hP hlt hp)
    omega
  exact ⟨_, hy, by rw [he, hz, Int.cast_zero], k, (sub_add_cancel _ _).symm⟩

end Q484.Mixed
