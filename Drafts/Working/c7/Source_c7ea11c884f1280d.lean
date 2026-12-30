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
  let a : Fin n → E := f ∘ w
  have ha : LinearIndependent ℝ a := hw.map (f := f) (by rw [LinearMap.ker_eq_bot.mpr (show Function.Injective f from Subtype.val_injective)]; exact disjoint_bot_right)
  have hs : span ℝ (Set.range a) ≤ LinearMap.ker Φ.toLinearMap := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (w i).property)
  have hn : v₀ ∉ span ℝ (Set.range a) := by
    intro h
    have hz : Φ v₀ = 0 := hs h
    rw [lift] at hz
    exact (by positivity : (0:ℝ) < g).ne' hz
  refine ⟨Fin.snoc a v₀, fun i => by rw [Fin.snoc_castSucc]; rfl, Fin.snoc_last _ _, linearIndependent_finSnoc.mpr ⟨ha,hn⟩, ?_⟩
  rw [Fin.range_snoc]
  apply le_antisymm
  · apply span_le.mpr
    rintro x (rfl | ⟨i,rfl⟩)
    · exact hv₀
    · exact (sat (w i)).mp (by rw [← hk]; exact subset_span (Set.mem_range_self i))
  · intro x hx
    obtain ⟨y,hy,hz,k,rfl⟩ := decomp x hx
    have hy' : (⟨y,hz⟩ : LinearMap.ker Φ.toLinearMap) ∈ span ℤ (Set.range w) := by rw [hk]; exact (sat _).mpr hy
    have hmap : y ∈ (span ℤ (Set.range w)).map (f.restrictScalars ℤ) := ⟨_,hy',rfl⟩
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hym : y ∈ span ℤ (Set.range a) := hmap
    apply Submodule.add_mem
    · exact span_mono (Set.subset_insert v₀ (Set.range a)) hym
    · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))
end Q484.OneEquation
