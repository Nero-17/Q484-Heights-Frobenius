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
    obtain ⟨x,hx,hn⟩ := nonzero
    obtain ⟨z,hz⟩ := integral x hx
    have hne : z ≠ 0 := by intro he; rw [he, Int.cast_zero] at hz; exact hn hz
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(-z).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, hz, ← Int.cast_neg, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    · refine ⟨z.toNat, by omega, x, hx, ?_⟩
      rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg h.le]
  let g := Nat.find hex
  obtain ⟨hg,v,hv,hval⟩ := Nat.find_spec hex
  refine ⟨g,hg,v,hv,hval,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := integral x hx
  have hg0 : (0 : ℤ) < g := by exact_mod_cast hg
  have hmem := L.sub_mem hx (L.smul_mem (z / (g:ℤ)) hv)
  have heq : Φ (x - (z / (g:ℤ)) • v) = ((z % (g : ℤ) : ℤ) : ℝ) := by
    rw [map_sub, map_zsmul, hz, hval, zsmul_eq_mul, Int.emod_def]
    push_cast
    ring
  have hnon := Int.emod_nonneg z hg0.ne'
  have hlt := Int.emod_lt_of_pos z hg0
  have hzero : z % (g : ℤ) = 0 := by
    by_contra hne
    have hmin : g ≤ (z % (g:ℤ)).toNat := by
      apply Nat.find_min' hex
      refine ⟨by omega, _, hmem, ?_⟩
      rw [heq, ← Int.cast_natCast ((z % (g : ℤ)).toNat), Int.toNat_of_nonneg hnon]
    omega
  exact ⟨_, hmem, by rw [heq, hzero, Int.cast_zero], z / (g:ℤ), (sub_add_cancel _ _).symm⟩

end Q484.Mixed
