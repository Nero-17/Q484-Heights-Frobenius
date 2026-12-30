import Mathlib

namespace Q484.Mixed

theorem bench15_B07 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by

  classical
  let P := fun n : ℕ => 0 < n ∧ ∃ v ∈ L, Φ v = (n : ℝ)
  have ex : ∃ n, P n := by
    obtain ⟨x, hx, hn⟩ := nonzero
    obtain ⟨a, ha⟩ := integral x hx
    have hne : a ≠ 0 := by intro h; simp [h] at ha; exact hn ha
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(-a).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, ha, ← Int.cast_neg, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    · refine ⟨a.toNat, by omega, x, hx, ?_⟩
      rw [ha, ← Int.cast_natCast, Int.toNat_of_nonneg h.le]
  let g := Nat.find ex
  obtain ⟨hg, v, hv, he⟩ := Nat.find_spec ex
  refine ⟨g, hg, v, hv, he, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := integral x hx
  let y := x - (a / (g : ℤ)) • v
  have hy : y ∈ L := L.sub_mem hx (L.smul_mem _ hv)
  have hm : Φ y = ((a % (g : ℤ) : ℤ) : ℝ) := by
    dsimp [y]
    rw [map_sub, map_zsmul, ha, he, zsmul_eq_mul, Int.emod_def]
    push_cast
    change (a : ℝ) - ((a / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = _
    ring
  have hgp : 0 < (g : ℤ) := by exact_mod_cast hg
  have hr := Int.emod_nonneg a hgp.ne'
  have hs := Int.emod_lt_of_pos a hgp
  have hz : a % (g : ℤ) = 0 := by
    by_contra h
    have hP : P (a % (g : ℤ)).toNat := by
      refine ⟨by omega, y, hy, ?_⟩
      rw [hm]
      exact_mod_cast (Int.toNat_of_nonneg hr).symm
    have hmin : g ≤ (a % (g : ℤ)).toNat := Nat.find_min' ex hP
    omega
  refine ⟨y, hy, by rw [hm, hz, Int.cast_zero], a / (g : ℤ), ?_⟩
  exact (sub_add_cancel _ _).symm
end Q484.Mixed
