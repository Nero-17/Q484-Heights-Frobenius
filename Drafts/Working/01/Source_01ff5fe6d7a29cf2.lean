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

  let F := LinearMap.ker Φ.toLinearMap
  let a : Fin n → E := fun i => (w i : E)
  have hi : LinearIndependent ℝ a := hw.map' F.subtype (Submodule.ker_subtype F)
  have hs : span ℝ (Set.range a) ≤ F := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (w i).property)
  have hn : v₀ ∉ span ℝ (Set.range a) := by
    intro h
    have hz : Φ v₀ = 0 := hs h
    exact (show (g:ℝ) ≠ 0 by positivity) (lift.symm.trans hz)
  refine ⟨Fin.snoc a v₀, fun i => by simp [a], by simp, linearIndependent_finSnoc.mpr ⟨hi,hn⟩, ?_⟩
  rw [Fin.range_snoc]
  apply le_antisymm
  · apply span_le.mpr
    rintro x (rfl | ⟨i,rfl⟩)
    · exact hv₀
    · exact (sat (w i)).mp (hk ▸ (subset_span (Set.mem_range_self i) : w i ∈ span ℤ (Set.range w)))
  · intro x hx
    obtain ⟨y,hy,hy0,k,rfl⟩ := decomp x hx
    apply Submodule.add_mem
    · let z : F := ⟨y,hy0⟩
      have hz : z ∈ span ℤ (Set.range w) := by rw [hk]; exact (sat z).mpr hy
      have hle : span ℤ (Set.range w) ≤ (span ℤ (insert v₀ (Set.range a))).comap (F.subtype.restrictScalars ℤ) := by
        apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i) : a i ∈ insert v₀ (Set.range a))
      exact hle hz
    · exact Submodule.smul_mem _ _ (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
