import Q484.Compression.BoxLayer

namespace Q484.Compression
open Q484.Smooth
open scoped Classical

theorem earlyN5JetRead56 {σ Z T : Type} [Fintype σ] [DecidableEq σ] [Fintype Z]
    [AddCommGroup T] [Module ℂ T] (full : Finset σ) (m J L k : ℕ)
    (first : RetainedBox full m J × Z → Prop)
    (direction : T)
    (differential : T →ₗ[ℂ] ((RetainedBox full m J × Z → ℂ) →ₗ[ℂ]
      (RetainedBox full m J × Z → ℂ)))
    (e : (RetainedBox full m J × Z) ≃
        (((↥full → Fin m) × Z) × ↥(jetIndices (fullᶜ).card J)))
    (hdegree : ∀ i, (e i).2.val = (retainedBoxEquiv full m J i.1).2.val) :
    let A := LinearMap.toMatrix' (differential direction)
    let B := A.reindex e e
    let marked := fun z => first (e.symm z)
    ∀ z, (z.2.val ∈ jetIndices (fullᶜ).card (J-L^k*m) ↔
      blockDegree fullᶜ (e.symm z).1.val.val < J-L^k*m) ∧
      ((marked z ∧ ¬ ¬ first (e.symm z)) ∨ (¬ marked z ∧ ¬ first (e.symm z))) ∧
      ∀ x : RetainedBox full m J × Z → ℂ,
        B.mulVecLin (fun j => x (e.symm j)) z = differential direction x (e.symm z) := by
  intro A B marked z
  refine ⟨?_, ?_, ?_⟩
  · have he := hdegree (e.symm z)
    rw [e.apply_symm_apply] at he
    rw [he, mem_jetIndices]
    change jetDegree (retainedBoxEquiv full m J (e.symm z).1).2.val < J-L^k*m ↔ _
    rw [retainedBoxEquiv_degree]
  · by_cases h : first (e.symm z)
    · exact Or.inl ⟨h, not_not.mpr h⟩
    · exact Or.inr ⟨h, h⟩
  · intro x
    dsimp only [B]
    rw [Matrix.mulVecLin_reindex]
    change A.mulVecLin (fun i => x (e.symm (e i))) (e.symm z) = _
    simp only [e.symm_apply_apply]
    exact congrFun (LinearMap.toMatrix'_mulVec (differential direction) x) (e.symm z)

end Q484.Compression
