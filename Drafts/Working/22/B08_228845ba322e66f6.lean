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
  let v : Fin (n+1) → E := Fin.snoc (fun i => (w i : E)) v₀
  have hcast (i : Fin n) : v i.castSucc = (w i : E) := by simp [v]
  have hlast : v (Fin.last n) = v₀ := by simp [v]
  have hker (i : Fin n) : Φ (w i : E) = 0 := (w i).property
  refine ⟨v, hcast, hlast, ?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff] at hw ⊢
    intro a ha
    rw [Fin.sum_univ_castSucc, hlast] at ha
    simp only [hcast] at ha
    have hz := congrArg Φ ha
    simp only [map_add, map_sum, map_smul, hker, mul_zero, Finset.sum_const_zero,
      zero_add, lift, smul_eq_mul, map_zero] at hz
    have hlast0 := (mul_eq_zero.mp hz).resolve_right (by positivity)
    rw [hlast0, zero_smul, add_zero] at ha
    have hsum : ∑ i : Fin n, a i.castSucc • w i = 0 := by
      apply Subtype.ext
      simpa using ha
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hlast0
    · exact hw (fun i => a i.castSucc) hsum i
  · apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hlast]
      exact hv₀
    · rw [hcast]
      apply (sat _).mp
      rw [← hk]
      exact subset_span (Set.mem_range_self i)
  · intro x hx
    obtain ⟨y, hy, hy0, k, rfl⟩ := decomp x hx
    apply add_mem
    · let z : LinearMap.ker Φ.toLinearMap := ⟨y, hy0⟩
      have hz : z ∈ span ℤ (Set.range w) := by rw [hk]; exact (sat z).mpr hy
      change (z : E) ∈ span ℤ (Set.range v)
      let f := (LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ
      have hsub : span ℤ (Set.range w) ≤ (span ℤ (Set.range v)).comap f := by
        apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        change (w i : E) ∈ span ℤ (Set.range v)
        rw [← hcast]
        exact subset_span (Set.mem_range_self _)
      exact hsub hz
    · apply Submodule.smul_mem
      rw [← hlast]
      exact subset_span (Set.mem_range_self _)

end Q484.OneEquation
