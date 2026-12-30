import Mathlib

namespace Q484.Mixed

theorem bench15_B07 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by

  classical
  let P := fun g : ℕ => 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ)
  have hex : ∃ g, P g := by
    obtain ⟨x,hx,hne⟩ := nonzero
    obtain ⟨n,hn⟩ := integral x hx
    have hn0 : n ≠ 0 := by intro h; simp [h] at hn; exact hne hn
    rcases lt_or_gt_of_ne hn0 with h|h
    · refine ⟨(-n).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, hn, ← Int.cast_neg, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    · refine ⟨n.toNat, by omega, x, hx, ?_⟩
      rw [hn, ← Int.cast_natCast, Int.toNat_of_nonneg h.le]
  let g := Nat.find hex
  obtain ⟨hg,v,hv,he⟩ := Nat.find_spec hex
  refine ⟨g,hg,v,hv,he,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := integral x hx
  let k := n / (g:ℤ)
  have hpos : 0 < (g:ℤ) := by exact_mod_cast hg
  have hr := Int.emod_nonneg n hpos.ne'
  have hlt := Int.emod_lt_of_pos n hpos
  have hy := L.sub_mem hx (L.smul_mem k hv)
  have heq : Φ (x - k • v) = ((n % (g:ℤ) : ℤ) : ℝ) := by
    rw [map_sub, map_zsmul, hn, he, zsmul_eq_mul, Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    dsimp [k]
    ring
  refine ⟨_, hy, ?_, k, (sub_add_cancel _ _).symm⟩
  rw [heq]
  suffices n % (g:ℤ) = 0 by simp [this]
  by_contra hnz
  have hcast (a : ℤ) (ha : 0 ≤ a) : (a:ℝ) = (a.toNat:ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg ha]
  have hm : g ≤ (n % (g:ℤ)).toNat := Nat.find_min' hex ⟨by omega, _, hy, heq.trans (hcast _ hr)⟩
  omega
end Q484.Mixed
