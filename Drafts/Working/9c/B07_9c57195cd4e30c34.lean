import Mathlib

namespace Q484.Mixed

theorem bench15_B07 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by
  classical
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ x ∈ L, Φ x = (n : ℝ)
  have hp : ∃ n, P n := by
    obtain ⟨x,hx,hn⟩ := nonzero
    obtain ⟨m,hm⟩ := integral x hx
    have hm0 : m ≠ 0 := by intro h; simp [hm,h] at hn
    rcases lt_or_gt_of_ne hm0 with h|h
    · refine ⟨(-m).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, hm, ← Int.cast_neg, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    · refine ⟨m.toNat, by omega, x, hx, ?_⟩
      rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg h.le]
  obtain ⟨hg,v,hv,he⟩ := Nat.find_spec hp
  refine ⟨Nat.find hp,hg,v,hv,he,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := integral x hx
  let g := Nat.find hp
  let k := m / (g : ℤ)
  have hgpos : 0 < (g : ℤ) := by exact_mod_cast hg
  have hy := L.sub_mem hx (L.smul_mem k hv)
  have hr : Φ (x - k • v) = ((m % (g : ℤ) : ℤ) : ℝ) := by
    rw [map_sub, map_zsmul, zsmul_eq_mul, hm, he, Int.emod_def]
    push_cast
    unfold k g
    ring
  refine ⟨_,hy,?_,k,(sub_add_cancel _ _).symm⟩
  rw [hr]
  have h0 := Int.emod_nonneg m (ne_of_gt hgpos)
  have h1 := Int.emod_lt_of_pos m hgpos
  suffices m % (g : ℤ) = 0 by simp [this]
  by_contra h
  have castrem (z : ℤ) (hz : 0 ≤ z) : (z : ℝ) = (z.toNat : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
  have hmin : g ≤ (m % (g : ℤ)).toNat := Nat.find_min' hp ⟨by omega,_,hy,hr.trans (castrem _ h0)⟩
  omega
end Q484.Mixed
