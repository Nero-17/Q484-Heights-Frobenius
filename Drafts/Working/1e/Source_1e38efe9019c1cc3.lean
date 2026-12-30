import Mathlib

namespace Q484.Mixed

theorem bench15_B07 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by

  classical
  let P : ℕ → Prop := fun g => 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ)
  have hex : ∃ g, P g := by
    obtain ⟨x, hx, hne⟩ := nonzero
    obtain ⟨n, hn⟩ := integral x hx
    have hne' : n ≠ 0 := by intro h; simp [h] at hn; exact hne hn
    rcases lt_or_gt_of_ne hne' with h | h
    · refine ⟨(-n).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, hn, ← Int.cast_neg]
      exact_mod_cast (show -n = ((-n).toNat : ℤ) by omega)
    · refine ⟨n.toNat, by omega, x, hx, ?_⟩
      rw [hn]
      exact_mod_cast (show n = (n.toNat : ℤ) by omega)
  let g := Nat.find hex
  obtain ⟨hg, v, hv, hv'⟩ : P g := Nat.find_spec hex
  refine ⟨g, hg, v, hv, hv', ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := integral x hx
  let y := x - (n / (g : ℤ)) • v
  have hy : y ∈ L := L.sub_mem hx (L.smul_mem _ hv)
  have hy' : Φ y = ((n % (g : ℤ) : ℤ) : ℝ) := by
    dsimp [y]
    rw [map_sub, map_zsmul, hn, hv', zsmul_eq_mul, Int.emod_def]
    push_cast
    ring
  refine ⟨y, hy, ?_, n / (g : ℤ), (sub_add_cancel _ _).symm⟩
  have hpos : 0 < (g : ℤ) := by omega
  have hlo := Int.emod_nonneg n hpos.ne'
  have hhi := Int.emod_lt_of_pos n hpos
  have hz : n % (g : ℤ) = 0 := by
    by_contra h
    have hp : P (n % (g : ℤ)).toNat := by
      refine ⟨by omega, y, hy, ?_⟩
      rw [hy']
      exact_mod_cast (show n % (g : ℤ) = ((n % (g : ℤ)).toNat : ℤ) by omega)
    have hmin : g ≤ (n % (g : ℤ)).toNat := Nat.find_min' hex hp
    omega
  simpa [hz] using hy'
end Q484.Mixed
