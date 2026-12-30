import Mathlib

namespace Q484.Mixed

theorem bench15_B07 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by
  classical
  obtain ⟨u, hu, hne⟩ := nonzero
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ v ∈ L, Φ v = (n : ℝ)
  have hp : ∃ n, P n := by
    obtain ⟨n, hn⟩ := integral u hu
    have hn0 : n ≠ 0 := by intro h; simp [h, hn] at hne
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn0, ?_⟩
    rcases le_total 0 n with h | h
    · refine ⟨u, hu, ?_⟩
      rw [hn, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
    · refine ⟨-u, L.neg_mem hu, ?_⟩
      rw [map_neg, hn, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg]
  let g := Nat.find hp
  obtain ⟨hg, v, hv, he⟩ : P g := Nat.find_spec hp
  refine ⟨g, hg, v, hv, he, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := integral x hx
  let y := x - (n / (g:ℤ)) • v
  have hy : y ∈ L := L.sub_mem hx (L.smul_mem _ hv)
  have hm : Φ y = ((n % (g:ℤ) : ℤ) : ℝ) := by
    dsimp [y]
    rw [map_sub, map_zsmul, hn, he, zsmul_eq_mul, Int.emod_def]
    push_cast
    ring
  have hpos : (0:ℤ) < g := by exact_mod_cast hg
  have lo := Int.emod_nonneg n hpos.ne'
  have hi := Int.emod_lt_of_pos n hpos
  have hzero : n % (g:ℤ) = 0 := by
    by_contra h
    have hmin : g ≤ (n % (g:ℤ)).toNat := Nat.find_min' hp ⟨by omega, y, hy, by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg lo).symm⟩
    omega
  refine ⟨y, hy, by simp [hm, hzero], n / (g:ℤ), ?_⟩
  exact (sub_add_cancel _ _).symm
end Q484.Mixed
