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
  let v : Fin (n+1) → E := Fin.snoc (fun i => (w i : E)) v₀
  have hi : ∀ i : Fin n, v i.castSucc = (w i : E) := by intro i; simp [v]
  have hl : v (Fin.last n) = v₀ := by simp [v]
  have hwk (i : Fin n) : Φ (w i : E) = 0 := (w i).property
  refine ⟨v, hi, hl, ?_, le_antisymm (span_le.mpr ?_) ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_castSucc] at ha
    simp only [hi, hl] at ha
    have hap := congrArg Φ ha
    simp only [map_add, map_sum, map_smul, hwk, mul_zero, Finset.sum_const_zero, zero_add, lift, smul_eq_mul, map_zero] at hap
    have hlast := (mul_eq_zero.mp hap).resolve_right (by positivity)
    rw [hlast, zero_smul, add_zero] at ha
    have hker : ∑ i : Fin n, a i.castSucc • w i = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using ha
    have hf := Fintype.linearIndependent_iff.mp hw (fun i => a i.castSucc) hker
    intro i
    exact Fin.lastCases hlast hf i
  · rintro _ ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rwa [hl]
    · rw [hi]
      apply (sat (w j)).mp
      rw [← hk]
      exact subset_span (Set.mem_range_self j)
  · intro x hx
    obtain ⟨y,hy,hy0,k,rfl⟩ := decomp x hx
    apply Submodule.add_mem
    · let z : LinearMap.ker Φ.toLinearMap := ⟨y,hy0⟩
      have hz : z ∈ span ℤ (Set.range w) := by rw [hk, sat]; exact hy
      change (z : E) ∈ span ℤ (Set.range v)
      clear_value z
      induction hz using Submodule.span_induction with
      | mem a h =>
        obtain ⟨i,rfl⟩ := h
        exact subset_span ⟨i.castSucc, hi i⟩
      | zero => exact zero_mem _
      | add a b _ _ h₁ h₂ => exact add_mem h₁ h₂
      | smul a b _ h => exact Submodule.smul_mem _ a h
    · exact Submodule.smul_mem _ k (subset_span ⟨Fin.last n, hl⟩)

end Q484.OneEquation
