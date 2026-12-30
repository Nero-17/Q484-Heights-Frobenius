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
  have hp : ∃ g, P g := by
    obtain ⟨x,hx,hn⟩ := nonzero
    obtain ⟨n,he⟩ := integral x hx
    have hn' : n ≠ 0 := by intro h; apply hn; simp [he,h]
    by_cases h : 0 < n
    · exact ⟨n.toNat, by omega, x, hx, by rw [he]; exact_mod_cast (show n = (n.toNat : ℤ) by omega)⟩
    · refine ⟨(-n).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, he]
      exact_mod_cast (show -n = ((-n).toNat : ℤ) by omega)
  let g := Nat.find hp
  obtain ⟨hg,v,hv,hgv⟩ := (show P g from Nat.find_spec hp)
  refine ⟨g,hg,v,hv,hgv,?_⟩
  intro x hx
  obtain ⟨n,he⟩ := integral x hx
  let y := x - (n / (g:ℤ)) • v
  have hy : y ∈ L := L.sub_mem hx (L.smul_mem _ hv)
  have hval : Φ y = ((n % (g:ℤ) : ℤ) : ℝ) := by
    dsimp [y]
    rw [map_sub, map_zsmul, zsmul_eq_mul, he, hgv, Int.emod_def]
    push_cast
    ring
  refine ⟨y,hy,?_,n / (g:ℤ),(sub_add_cancel _ _).symm⟩
  have hg' : 0 < (g:ℤ) := by exact_mod_cast hg
  have h₁ := Int.emod_nonneg n hg'.ne'
  have h₂ := Int.emod_lt_of_pos n hg'
  have hz : n % (g:ℤ) = 0 := by
    by_contra h
    have hmin : g ≤ (n % (g:ℤ)).toNat := Nat.find_min' hp ⟨by omega, y, hy, by
      rw [hval]; exact_mod_cast (show n % (g:ℤ) = ((n % (g:ℤ)).toNat : ℤ) by omega)⟩
    omega
  simpa [hz] using hval
end Q484.Mixed
