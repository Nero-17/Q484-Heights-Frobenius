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

  classical
  let f := (LinearMap.ker Φ.toLinearMap).subtype
  let a : Fin n → E := f ∘ w
  have ha : LinearIndependent ℝ a := hw.map (f := f) (by
    rw [LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _)]
    exact disjoint_bot_right)
  have hs : span ℝ (Set.range a) ≤ LinearMap.ker Φ.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (w i).property
  refine ⟨Fin.snoc a v₀, fun i => Fin.snoc_castSucc .., Fin.snoc_last .., ?_, ?_⟩
  · refine linearIndependent_finSnoc.mpr ⟨ha, fun h => ?_⟩
    have hz : Φ v₀ = 0 := hs h
    rw [lift] at hz
    exact (Nat.cast_ne_zero.mpr hg.ne') hz
  · rw [Fin.range_snoc]
    apply le_antisymm
    · apply span_le.mpr
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hv₀
      · apply (sat (w i)).mp
        rw [← hk]
        exact subset_span ⟨i, rfl⟩
    · intro x hx
      obtain ⟨y, hy, hz, k, rfl⟩ := decomp x hx
      apply Submodule.add_mem
      · have hyK := (sat ⟨y, hz⟩).mpr hy
        have hm : y ∈ K.map (f.restrictScalars ℤ) := ⟨⟨y, hz⟩, hyK, rfl⟩
        rw [← hk, Submodule.map_span, ← Set.range_comp] at hm
        exact (span_mono (Set.subset_insert v₀ (Set.range a))) hm
      · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
