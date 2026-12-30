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
  let W : Fin n → E := fun i => (w i : E)
  have hker : span ℝ (Set.range W) ≤ LinearMap.ker Φ.toLinearMap := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (w i).property)
  have hli : LinearIndependent ℝ W := hw.map' (LinearMap.ker Φ.toLinearMap).subtype (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  have hnot : v₀ ∉ span ℝ (Set.range W) := by
    intro h
    have hz : Φ v₀ = 0 := hker h
    rw [lift] at hz
    exact (show (g:ℝ) ≠ 0 by positivity) hz
  refine ⟨Fin.snoc W v₀, fun i => by simp [W], by simp, linearIndependent_finSnoc.mpr ⟨hli,hnot⟩, ?_⟩
  rw [Fin.range_snoc]
  apply le_antisymm
  · apply span_le.mpr
    rintro x (rfl | ⟨i,rfl⟩)
    · exact hv₀
    · exact (sat (w i)).mp (hk ▸ subset_span (Set.mem_range_self i) : w i ∈ K)
  · intro x hx
    obtain ⟨y,hy,hz,k,rfl⟩ := decomp x hx
    apply add_mem
    · let z : LinearMap.ker Φ.toLinearMap := ⟨y,hz⟩
      have hmem := (sat z).mpr hy
      rw [← hk] at hmem
      let φ := (LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ
      have hh : y ∈ (span ℤ (Set.range w)).map φ := ⟨z,hmem,rfl⟩
      rw [map_span] at hh
      have hs : φ '' Set.range w ⊆ insert v₀ (Set.range W) := by
        rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
        exact Set.mem_insert_of_mem _ ⟨i,rfl⟩
      exact span_mono hs hh
    · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
