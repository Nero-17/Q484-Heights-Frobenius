import Mathlib

namespace Q484.Division

theorem n4ReferenceGamma :
∀ {K L C V : Type} [Field K] [NormedField L] [CompleteSpace L]
  [NormedField C] [Algebra K L] [Algebra K C]
  (φ : L →+* C) (hφ : Isometry φ)
  (ha : ∀ z : K, φ (algebraMap K L z) = algebraMap K C z)
  (point : V → C) (mem : ∀ i, point i ∈ closure (Set.range (algebraMap K C))),
  ∃! Γ : V → L, (fun i => φ (Γ i)) = point := by
  intro K L C V _ _ _ _ _ _ φ hφ ha point mem
  have hsub : Set.range (algebraMap K C) ⊆ Set.range φ := by
    rintro _ ⟨z, rfl⟩
    exact ⟨algebraMap K L z, ha z⟩
  have lift : ∀ i, ∃ y : L, φ y = point i := fun i =>
    closure_minimal hsub hφ.isClosedEmbedding.isClosed_range (mem i)
  choose Γ hΓ using lift
  refine ⟨Γ, funext hΓ, ?_⟩
  intro other hother
  funext i
  exact hφ.injective ((congrFun hother i).trans (hΓ i).symm)

end Q484.Division
