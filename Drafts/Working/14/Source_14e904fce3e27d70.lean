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
  · rw [linearIndependent_finSnoc]
    constructor
    · exact hw.map' (LinearMap.ker Φ.toLinearMap).subtype (Submodule.ker_subtype _)
    · have hs : span ℝ (Set.range f) ≤ LinearMap.ker Φ.toLinearMap := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (w i).property)
      intro h
      have hz : Φ v₀ = 0 := hs h
      rw [lift] at hz
      exact (Nat.cast_ne_zero.mpr hg.ne') hz
  · rw [Fin.range_snoc]
    apply le_antisymm
    · apply span_le.mpr
      rintro x (rfl | ⟨i,rfl⟩)
      · exact hv₀
      · apply (sat (w i)).mp
        rw [← hk]
        exact subset_span ⟨i,rfl⟩
    · intro x hx
      obtain ⟨y,hy,hz,k,rfl⟩ := decomp x hx
      let z : LinearMap.ker Φ.toLinearMap := ⟨y,hz⟩
      let p := span ℤ (insert v₀ (Set.range f))
      have hs : K ≤ p.comap ((LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ) := by
        rw [← hk]
        apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact subset_span (Set.mem_insert_of_mem _ (show f i ∈ Set.range f from ⟨i,rfl⟩))
      exact p.add_mem (hs ((sat z).mpr hy)) (p.smul_mem k (subset_span (Set.mem_insert _ _)))
end Q484.OneEquation
