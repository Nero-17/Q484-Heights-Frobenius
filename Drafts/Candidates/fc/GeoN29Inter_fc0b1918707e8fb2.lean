import Q484.JointCrystal.CMReferenceDescent
import Q484.JointCrystal.CMReferenceHodge

namespace Q484.JointCrystal

/-- The two endpoint bounds and the descent use the same indexed actions.
The sign is global across every entry and every endomorphism. -/
theorem geoN29Inter (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K]
    (A B : ι → Matrix (Fin 2) (Fin 2) K)
    (upper : ∀ T ∈ ({A, B} : Set (ι → Matrix (Fin 2) (Fin 2) K)),
      Algebra.trdeg k (cmOperatorField k T) ≤ 3)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Matrix (Fin 2) (Fin 2) K) (detX : X.det = 1)
    (hx : ∀ a, X * A a = B a * X) :
    Algebra.trdeg k (cmOperatorField k A) ≤ 3 ∧
    Algebra.trdeg k (cmOperatorField k B) ≤ 3 ∧
    (∀ i j, IsAlgebraic ↥(cmOperatorField k A ⊔ cmOperatorField k B) (X i j)) ∧
    (∀ Y : Matrix (Fin 2) (Fin 2) K, Y.det = 1 →
      (∀ a, Y * A a = B a * Y) → Y = X ∨ Y = -X) := by
  refine ⟨upper A (by simp), upper B (by simp), ?_, ?_⟩
  · refine cmReferenceDescent (cmOperatorField k A ⊔ cmOperatorField k B) A B
      ?_ ?_ spanA X detX hx
    · intro a i j
      apply (show cmOperatorField k A ≤ cmOperatorField k A ⊔ cmOperatorField k B from le_sup_left)
      exact IntermediateField.subset_adjoin k _ ⟨(a,i,j), rfl⟩
    · intro a i j
      apply (show cmOperatorField k B ≤ cmOperatorField k A ⊔ cmOperatorField k B from le_sup_right)
      exact IntermediateField.subset_adjoin k _ ⟨(a,i,j), rfl⟩
  · intro Y detY hy
    exact Q484.Crystal.quaternion_intertwiner_sign A B spanA Y X detY detX hy hx

end Q484.JointCrystal
