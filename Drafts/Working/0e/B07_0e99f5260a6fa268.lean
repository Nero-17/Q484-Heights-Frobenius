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
  have hp : ∃ n, P n := by
    obtain ⟨x,hx,hne⟩ := nonzero
    obtain ⟨n,hn⟩ := integral x hx
    have hn0 : n ≠ 0 := by intro h; simp [h] at hn; exact hne hn
    rcases lt_or_gt_of_ne hn0 with h | h
    · refine ⟨(-n).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, hn, ← Int.cast_neg]
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -n)).symm
    · refine ⟨n.toNat, by omega, x, hx, ?_⟩
      rw [hn]
      exact_mod_cast (Int.toNat_of_nonneg h.le).symm
  let g := Nat.find hp
  obtain ⟨hg,v,hv,hΦ⟩ := (Nat.find_spec hp : P g)
  refine ⟨g,hg,v,hv,hΦ,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := integral x hx
  let y := x - (n / (g:ℤ)) • v
  have hy : y ∈ L := L.sub_mem hx (L.smul_mem _ hv)
  have he : Φ y = ((n % (g:ℤ) : ℤ) : ℝ) := by
    unfold y
    rw [map_sub, map_zsmul, hn, hΦ, zsmul_eq_mul, Int.emod_def]
    push_cast
    ring
  have h0 : 0 < (g:ℤ) := by exact_mod_cast hg
  have hr := Int.emod_nonneg n (ne_of_gt h0)
  have hlt := Int.emod_lt_of_pos n h0
  have hz : n % (g:ℤ) = 0 := by
    by_contra h
    have hP : P (n % (g:ℤ)).toNat := by
      refine ⟨by omega, y, hy, ?_⟩
      rw [he]
      exact_mod_cast (Int.toNat_of_nonneg hr).symm
    have hm : g ≤ (n % (g:ℤ)).toNat := Nat.find_min' hp hP
    omega
  exact ⟨y,hy,by rw [he,hz,Int.cast_zero], n / (g:ℤ), (sub_add_cancel _ _).symm⟩
end Q484.Mixed
