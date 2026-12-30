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
  let F := (LinearMap.ker Φ.toLinearMap).subtype
  let a : Fin n → E := F ∘ w
  have ha : LinearIndependent ℝ a := hw.map (f := F) (by rw [LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _)]; exact disjoint_bot_right)
  have hs : span ℝ (Set.range a) ≤ LinearMap.ker Φ.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (w i).property
  have hn : v₀ ∉ span ℝ (Set.range a) := by
    intro h
    have hz : Φ v₀ = 0 := hs h
    rw [lift] at hz
    exact (show (0:ℝ) < g by positivity).ne' hz
  refine ⟨Fin.snoc a v₀, fun i => Fin.snoc_castSucc .., Fin.snoc_last .., linearIndependent_finSnoc.mpr ⟨ha, hn⟩, ?_⟩
  rw [Fin.range_snoc]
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
      have hzK := (sat z).mpr hy
      rw [← hk] at hzK
      have hm : y ∈ (span ℤ (Set.range w)).map (F.restrictScalars ℤ) := ⟨z, hzK, rfl⟩
      rw [Submodule.map_span] at hm
      refine span_mono ?_ hm
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
