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
    obtain ⟨a, ha⟩ := integral x hx
    have hna : a ≠ 0 := by intro he; simp [ha, he] at hne
    rcases lt_or_gt_of_ne hna with hn | hp
    · refine ⟨(-a).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, ha, ← Int.cast_neg, ← Int.cast_natCast (R := ℝ)]
      congr 1
      omega
    · refine ⟨a.toNat, by omega, x, hx, ?_⟩
      rw [ha, ← Int.cast_natCast (R := ℝ)]
      congr 1
      omega
  obtain ⟨hg, v, hv, he⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hg, v, hv, he, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := integral x hx
  let g : ℕ := Nat.find hex
  have hgZ : 0 < (g : ℤ) := by exact_mod_cast hg
  have hr := Int.emod_nonneg a hgZ.ne.symm
  have hrlt := Int.emod_lt_of_pos a hgZ
  have hy := L.sub_mem hx (L.smul_mem (a / (g:ℤ)) hv)
  have hyval : Φ (x - (a / (g:ℤ)) • v) = ((a % (g:ℤ) : ℤ) : ℝ) := by
    rw [map_sub, map_zsmul, ha, he, zsmul_eq_mul, Int.emod_def]
    push_cast
    dsimp [g]
    ring
  refine ⟨_, hy, ?_, a / (g:ℤ), by abel⟩
  rw [hyval]
  by_cases hz : a % (g:ℤ) = 0
  · simp [hz]
  · have hmin : g ≤ (a % (g:ℤ)).toNat := by
      by_contra! hn
      apply Nat.find_min hex hn
      refine ⟨by omega, _, hy, ?_⟩
      rw [hyval, ← Int.cast_natCast (R := ℝ)]
      congr 1
      omega
    omega

end Q484.Mixed
