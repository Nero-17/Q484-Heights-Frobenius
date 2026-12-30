import JHeightField
import Q484.HeightSilvermanGeometric

namespace Q484.AddChange

variable {K I : Type} [Field K] [NumberField K] [Fintype I]

/-- The absolute height of an algebraic tuple has a value independent of
the finite field chosen to represent its coordinates. -/
theorem absoluteTupleHeight_unique (x : I → AlgebraicClosure K) :
    ∃! a : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (σ : F →ₐ[K] AlgebraicClosure K) (y : I → F),
      (∀ i, σ (y i) = x i) → affineHeight y = a := by
  obtain ⟨T, hT, u, hu⟩ := heightCoordinatesField x
  letI : NumberField T := hT
  refine ⟨affineHeight u, ?_, ?_⟩
  · intro F _ _ _ σ y hy
    exact affineHeight_common_field σ T.val y u (fun i => (hy i).trans (hu i).symm)
  · intro a ha
    exact (ha T T.val u hu).symm

end Q484.AddChange
