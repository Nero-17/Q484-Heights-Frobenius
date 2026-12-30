import Mathlib

namespace Q484.JointCrystal

theorem geoN30ConjugateEntries {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    (F : IntermediateField k L) (P Q : Matrix (Fin 2) (Fin 2) k)
    (X : ι → Matrix (Fin 2) (Fin 2) L)
    (hinv : P.map (algebraMap k L) * Q.map (algebraMap k L) = 1)
    (h : ∀ d i j, (Q.map (algebraMap k L) * X d * P.map (algebraMap k L)) i j ∈ F) :
    (∀ d i j, X d i j ∈ F) ∧
    IntermediateField.adjoin k
      (Set.range fun p : ι × Fin 2 × Fin 2 => X p.1 p.2.1 p.2.2) ≤ F := by
  have entries : ∀ d i j, X d i j ∈ F := by
    intro d i j
    have recover : P.map (algebraMap k L) *
        (Q.map (algebraMap k L) * X d * P.map (algebraMap k L)) *
        Q.map (algebraMap k L) = X d := by
      rw [← mul_assoc, ← mul_assoc, hinv, one_mul, mul_assoc, hinv, mul_one]
    rw [← recover]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    apply F.add_mem
    all_goals
      apply F.mul_mem _ (F.algebraMap_mem _)
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact F.add_mem (F.mul_mem (F.algebraMap_mem _) (h d _ _))
        (F.mul_mem (F.algebraMap_mem _) (h d _ _))
  refine ⟨entries, IntermediateField.adjoin_le_iff.mpr ?_⟩
  rintro _ ⟨⟨d,i,j⟩, rfl⟩
  exact entries d i j

end Q484.JointCrystal
