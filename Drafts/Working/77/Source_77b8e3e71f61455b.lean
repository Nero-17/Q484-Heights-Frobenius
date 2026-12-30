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
  let V : Fin (n+1) → E := Fin.snoc W v₀
  have hW : LinearIndependent ℝ W := hw.map' _ (Submodule.ker_subtype _)
  have hker : span ℝ (Set.range W) ≤ LinearMap.ker Φ.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (w i).property
  have hout : v₀ ∉ span ℝ (Set.range W) := by
    intro h
    have hz : Φ v₀ = 0 := hker h
    rw [lift] at hz
    exact (show (g:ℝ) ≠ 0 by positivity) hz
  refine ⟨V, fun i => Fin.snoc_castSucc .., Fin.snoc_last ..,
    linearIndependent_finSnoc.mpr ⟨hW,hout⟩, ?_⟩
  unfold V
  rw [Fin.range_snoc]
  apply le_antisymm
  · apply span_le.mpr
    rintro x (hx | hx)
    · exact hx ▸ hv₀
    · obtain ⟨i,rfl⟩ := hx
      exact (sat (w i)).mp (hk ▸ (subset_span (R := ℤ) (Set.mem_range_self i) : w i ∈ span ℤ (Set.range w)))
  · intro x hx
    obtain ⟨y,hy,hzero,k,rfl⟩ := decomp x hx
    apply Submodule.add_mem
    · let z : LinearMap.ker Φ.toLinearMap := ⟨y,hzero⟩
      have hz : z ∈ span ℤ (Set.range w) := by rw [hk]; exact (sat z).mpr hy
      let f : LinearMap.ker Φ.toLinearMap →ₗ[ℤ] E := (LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ
      have hm : y ∈ (span ℤ (Set.range w)).map f := ⟨z,hz,rfl⟩
      rw [map_span] at hm
      refine span_mono ?_ hm
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · exact Submodule.smul_mem _ k (subset_span (Set.mem_insert _ _))

end Q484.OneEquation
