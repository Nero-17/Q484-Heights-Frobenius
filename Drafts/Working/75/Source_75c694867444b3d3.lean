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
    obtain ⟨x, hx, hn⟩ := nonzero
    obtain ⟨n, he⟩ := integral x hx
    have hn' : n ≠ 0 := by intro h; simp [h, he] at hn
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn', ?_⟩
    rcases le_total 0 n with h|h
    · exact ⟨x, hx, by rw [he, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]⟩
    · exact ⟨-x, L.neg_mem hx, by rw [map_neg, he, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg]⟩
  let g := Nat.find hex
  obtain ⟨hg, v, hv, he⟩ := Nat.find_spec hex
  refine ⟨g, hg, v, hv, he, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := integral x hx
  let k := n / (g : ℤ)
  let y := x - k • v
  have hy : y ∈ L := L.sub_mem hx (L.smul_mem k hv)
  have hm : Φ y = ((n % (g : ℤ) : ℤ) : ℝ) := by
    change Φ v = (g : ℝ) at he
    simp only [y, map_sub, map_zsmul, hn, he, zsmul_eq_mul, Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast, k]
    ring
  have hp : 0 < (g : ℤ) := by exact_mod_cast hg
  have hl := Int.emod_nonneg n hp.ne'
  have hu := Int.emod_lt_of_pos n hp
  have hz : n % (g : ℤ) = 0 := by
    by_contra h
    have heq : Φ y = ((n % (g : ℤ)).toNat : ℝ) := by
      rw [hm]
      exact_mod_cast (Int.toNat_of_nonneg hl).symm
    have hmin : g ≤ (n % (g : ℤ)).toNat := Nat.find_min' hex ⟨by omega, y, hy, heq⟩
    omega
  exact ⟨y, hy, by rw [hm, hz, Int.cast_zero], k, (sub_add_cancel x (k • v)).symm⟩
end Q484.Mixed
