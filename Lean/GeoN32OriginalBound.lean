import GeoN30ConjugateEntries

namespace Q484.JointCrystal

open IntermediateField

theorem geoN32OriginalBound {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (F : IntermediateField k L) (P Q : Matrix (Fin 2) (Fin 2) k)
    (X : ι → Matrix (Fin 2) (Fin 2) L)
    (hinv : P.map (algebraMap k L) * Q.map (algebraMap k L) = 1)
    (h : ∀ d i j, (Q.map (algebraMap k L) * X d * P.map (algebraMap k L)) i j ∈ F)
    (hF : Algebra.trdeg k F ≤ 1) :
    Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range fun p : ι × Fin 2 × Fin 2 => X p.1 p.2.1 p.2.2)) ≤ 1 := by
  have hle := (geoN30ConjugateEntries F P Q X hinv h).2
  exact (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)).trans hF

end Q484.JointCrystal
