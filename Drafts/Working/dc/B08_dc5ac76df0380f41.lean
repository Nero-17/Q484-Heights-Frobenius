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
  have hv (i : Fin n) : v i.castSucc = (w i : E) := by simp [v]
  have hlast : v (Fin.last n) = v₀ := by simp [v]
  refine ⟨v, hv, hlast, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_castSucc, hlast] at ha
    simp only [hv] at ha
    have hz := congrArg Φ ha
    have hker (i : Fin n) : Φ (w i : E) = 0 := (w i).property
    simp [map_sum, map_smul, hker, lift] at hz
    have hal : a (Fin.last n) = 0 := by
      have hgp : (g : ℝ) ≠ 0 := by positivity
      exact hz.resolve_right (ne_of_gt hg)
    rw [hal, zero_smul, add_zero] at ha
    have hsub : ∑ i : Fin n, a i.castSucc • w i = 0 := by
      apply Subtype.ext
      simpa using ha
    have hinit := Fintype.linearIndependent_iff.mp hw (fun i => a i.castSucc) hsub
    intro j
    refine Fin.lastCases hal (fun i => ?_) j
    exact hinit i
  · apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases (motive := fun j => v j ∈ L) ?_ (fun j => ?_) i
      · rwa [hlast]
      · rw [hv, ← sat, ← hk]
        exact subset_span (Set.mem_range_self j)
    · intro x hx
      obtain ⟨y, hy, hy0, k, rfl⟩ := decomp x hx
      apply Submodule.add_mem
      · let z : LinearMap.ker Φ.toLinearMap := ⟨y, hy0⟩
        have hz : z ∈ span ℤ (Set.range w) := by rw [hk, sat]; exact hy
        change (z : E) ∈ span ℤ (Set.range v)
        generalize z = z1 at hz ⊢
        induction hz using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨j, rfl⟩ := ha
          exact subset_span ⟨j.castSucc, hv j⟩
        | zero => exact Submodule.zero_mem _
        | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
        | smul a b _ hb => exact Submodule.smul_mem _ a hb
      · exact Submodule.smul_mem _ k (subset_span ⟨Fin.last n, hlast⟩)

end Q484.OneEquation
