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
  have hi : LinearIndependent ℝ f := by
    have hi' := hw.map (f := (LinearMap.ker Φ.toLinearMap).subtype)
      (by rw [LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _)]; simp)
    exact hi'
  have hs : span ℝ (Set.range f) ≤ LinearMap.ker Φ.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (w i).property
  have hn : v₀ ∉ span ℝ (Set.range f) := by
    intro h
    have he : Φ v₀ = 0 := hs h
    rw [lift] at he
    exact (show (0:ℝ) < g by positivity).ne' he
  refine ⟨Fin.snoc f v₀, fun i => by simp [f], by simp, linearIndependent_finSnoc.mpr ⟨hi, hn⟩, ?_⟩
  rw [Fin.range_snoc]
  apply le_antisymm
  · apply span_le.mpr
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hv₀
    · exact (sat (w i)).mp (hk ▸ (subset_span (Set.mem_range_self i) : w i ∈ span ℤ (Set.range w)))
  · intro x hx
    obtain ⟨y, hy, hz, k, rfl⟩ := decomp x hx
    apply add_mem
    · let z : LinearMap.ker Φ.toLinearMap := ⟨y, hz⟩
      have h : z ∈ span ℤ (Set.range w) := hk.symm ▸ (sat z).mpr hy
      let p := ((LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ)
      have hm : p z ∈ (span ℤ (Set.range w)).map p := ⟨z, h, rfl⟩
      rw [Submodule.map_span] at hm
      refine (span_mono ?_ : span ℤ (p '' Set.range w) ≤ span ℤ (insert v₀ (Set.range f))) hm
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Set.mem_insert_of_mem _ (Set.mem_range_self i : f i ∈ Set.range f)
    · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
