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

  let f : Fin n → E := fun i => (w i : E)
  refine ⟨Fin.snoc f v₀, fun i => by simp [f], by simp, ?_, ?_⟩
  · apply linearIndependent_finSnoc.mpr
    constructor
    · exact hw.map (f := (LinearMap.ker Φ.toLinearMap).subtype)
        (by rw [Submodule.ker_subtype]; exact disjoint_bot_right)
    · have hle : span ℝ (Set.range f) ≤ LinearMap.ker Φ.toLinearMap := by
        apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact (w i).property
      intro hv
      have hz : Φ v₀ = 0 := hle hv
      rw [lift] at hz
      exact (by positivity : (0:ℝ) < g).ne' hz
  · rw [Fin.range_snoc]
    apply le_antisymm
    · apply span_le.mpr
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hv₀
      · apply (sat (w i)).mp
        rw [← hk]
        exact subset_span (Set.mem_range_self i)
    · intro x hx
      obtain ⟨y, hy, hz, k, rfl⟩ := decomp x hx
      apply Submodule.add_mem
      · let z : LinearMap.ker Φ.toLinearMap := ⟨y, hz⟩
        have hmem := (sat z).mpr hy
        rw [← hk] at hmem
        let j := (LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ
        have hsub : (span ℤ (Set.range w)).map j ≤ span ℤ (insert v₀ (Set.range f)) := by
          rw [Submodule.map_span]
          apply span_mono
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
        exact hsub ⟨z, hmem, rfl⟩
      · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))

end Q484.OneEquation
