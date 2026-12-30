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
  let z : Fin n → E := fun i => (w i : E)
  have hz : LinearIndependent ℝ z := hw.map' F.subtype (by simp)
  have hsub : span ℝ (Set.range z) ≤ F := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (w i).property
  have hnot : v₀ ∉ span ℝ (Set.range z) := by
    intro h
    have hv : Φ v₀ = 0 := hsub h
    exact (Nat.cast_ne_zero.mpr hg.ne' : (g : ℝ) ≠ 0) (lift.symm.trans hv)
  refine ⟨Fin.snoc z v₀, ?_, ?_, linearIndependent_finSnoc.mpr ⟨hz, hnot⟩, ?_⟩
  · intro i
    simp [z]
  · simp
  rw [Fin.range_snoc]
  apply le_antisymm
  · apply span_le.mpr
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hv₀
    · exact (sat _).mp (hk ▸ (subset_span (Set.mem_range_self i) : w i ∈ span ℤ (Set.range w)))
  · intro x hx
    obtain ⟨y, hy, hy0, k, rfl⟩ := decomp x hx
    apply Submodule.add_mem
    · let t : F := ⟨y, hy0⟩
      have ht : t ∈ span ℤ (Set.range w) := hk.symm ▸ (sat t).mpr hy
      let j := F.subtype.restrictScalars ℤ
      have hj : j t ∈ (span ℤ (Set.range w)).map j := ⟨t, ht, rfl⟩
      rw [Submodule.map_span] at hj
      exact span_mono (show j '' Set.range w ⊆ insert v₀ (Set.range z) by
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact Set.mem_insert_of_mem _ (Set.mem_range_self i)) hj
    · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
