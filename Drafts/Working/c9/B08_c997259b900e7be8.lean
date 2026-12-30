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
  let W := LinearMap.ker Φ.toLinearMap
  let z : Fin n → E := fun i => (w i : E)
  have hz : LinearIndependent ℝ z := by
    exact hw.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hs : span ℝ (Set.range z) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (w i).property
  have hnot : v₀ ∉ span ℝ (Set.range z) := by
    intro h
    have h0 : Φ v₀ = 0 := hs h
    exact (ne_of_gt (show (0:ℝ) < g by positivity)) (lift.symm.trans h0)
  refine ⟨Fin.snoc z v₀, fun i => Fin.snoc_castSucc .., Fin.snoc_last ..,
    linearIndependent_finSnoc.mpr ⟨hz, hnot⟩, ?_⟩
  rw [Fin.range_snoc]
  apply le_antisymm
  · apply span_le.mpr
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hv₀
    · apply (sat (w i)).mp
      rw [← hk]
      exact subset_span (Set.mem_range_self i)
  · intro x hx
    obtain ⟨y, hy, hφ, k, rfl⟩ := decomp x hx
    apply add_mem
    · let a : W := ⟨y, hφ⟩
      have ha : a ∈ span ℤ (Set.range w) := by
        rw [hk]
        exact (sat a).mpr hy
      let f := W.subtype.restrictScalars ℤ
      have hh : f a ∈ (span ℤ (Set.range w)).map f := ⟨a, ha, rfl⟩
      rw [Submodule.map_span] at hh
      refine (span_mono ?_ : span ℤ (f '' Set.range w) ≤ span ℤ (insert v₀ (Set.range z))) hh
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
