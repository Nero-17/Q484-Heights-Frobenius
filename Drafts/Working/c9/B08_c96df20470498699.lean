import Mathlib

namespace Q484.OneEquation
open Submodule

theorem bench15_B08 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (K : Submodule ℤ (LinearMap.ker Φ.toLinearMap))
    (sat : ∀ x : LinearMap.ker Φ.toLinearMap, x ∈ K ↔ (x : E) ∈ L)
    {n : ℕ} (w : Fin n → LinearMap.ker Φ.toLinearMap)
    (hw : LinearIndependent ℝ w) (hk : span ℤ (Set.range w) = K)
    (g : ℕ) (hg : 0 < g) (v₀ : E) (hv₀ : v₀ ∈ L) (lift : Φ v₀ = (g : ℝ))
    (decomp : ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v₀) :
    ∃ v : Fin (n+1) → E, (∀ i : Fin n, v i.castSucc = (w i : E)) ∧
      v (Fin.last n) = v₀ ∧ LinearIndependent ℝ v ∧ span ℤ (Set.range v) = L := by
  let f := (LinearMap.ker Φ.toLinearMap).subtype
  let p := f ∘ w
  have hi : LinearIndependent ℝ p := hw.map' f (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  have hs : span ℝ (Set.range p) ≤ LinearMap.ker Φ.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (w i).property
  have hn : v₀ ∉ span ℝ (Set.range p) := by
    intro h
    have hz : Φ v₀ = 0 := hs h
    exact (show (g:ℝ) ≠ 0 by positivity) (lift.symm.trans hz)
  refine ⟨Fin.snoc p v₀, fun i => by simp [p, f], Fin.snoc_last _ _, linearIndependent_finSnoc.mpr ⟨hi, hn⟩, ?_⟩
  rw [Fin.range_snoc]
  apply le_antisymm
  · apply span_le.mpr
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hv₀
    · exact (sat (w i)).mp (by rw [← hk]; exact subset_span (Set.mem_range_self i))
  · intro x hx
    obtain ⟨y, hy, hz, k, rfl⟩ := decomp x hx
    apply add_mem
    · let z : LinearMap.ker Φ.toLinearMap := ⟨y, hz⟩
      have h : z ∈ span ℤ (Set.range w) := by rw [hk]; exact (sat z).mpr hy
      have ht : span ℤ (Set.range w) ≤ (span ℤ (insert v₀ (Set.range p))).comap (f.restrictScalars ℤ) := by
        apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self (f := p) i))
      exact ht h
    · exact Submodule.smul_mem _ _ (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
