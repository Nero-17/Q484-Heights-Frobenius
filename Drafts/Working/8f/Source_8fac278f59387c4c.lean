import Mathlib

namespace Q484.Mixed

theorem bench15_B07 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by
  classical
  let P := fun g : ℕ => 0 < g ∧ ∃ v ∈ L, Φ v = (g:ℝ)
  have ex : ∃ g, P g := by
    obtain ⟨x,hx,h⟩ := nonzero
    obtain ⟨n,hn⟩ := integral x hx
    have hne : n ≠ 0 := by rintro rfl; simp [hn] at h
    rcases lt_or_gt_of_ne hne with hl | hl
    · refine ⟨(-n).toNat, by omega, -x, L.neg_mem hx, ?_⟩
      rw [map_neg, hn, ← Int.cast_neg]
      exact_mod_cast (show -n = ((-n).toNat:ℤ) by omega)
    · refine ⟨n.toNat, by omega, x, hx, ?_⟩
      rw [hn]
      exact_mod_cast (show n = (n.toNat:ℤ) by omega)
  let g := Nat.find ex
  obtain ⟨hg,v,hv,he⟩ := show P g from Nat.find_spec ex
  refine ⟨g,hg,v,hv,he,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := integral x hx
  let k := n / (g:ℤ)
  let y := x - k • v
  have hy : y ∈ L := L.sub_mem hx (L.smul_mem k hv)
  have hm : Φ y = ((n % (g:ℤ) : ℤ):ℝ) := by
    dsimp [y,k]
    rw [map_sub, map_zsmul, hn, he, zsmul_eq_mul, Int.emod_def]
    push_cast
    ring
  refine ⟨y,hy,?_,k,(sub_add_cancel _ _).symm⟩
  have h0 := Int.emod_nonneg n (by omega : (g:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos n (by omega : 0 < (g:ℤ))
  by_cases hz : n % (g:ℤ) = 0
  · simp [hm,hz]
  · have hh : P (n % (g:ℤ)).toNat := by
      refine ⟨by omega,y,hy,?_⟩
      rw [hm]
      exact_mod_cast (show n % (g:ℤ) = ((n % (g:ℤ)).toNat:ℤ) by omega)
    have : g ≤ (n % (g:ℤ)).toNat := Nat.find_min' ex hh
    omega
end Q484.Mixed
