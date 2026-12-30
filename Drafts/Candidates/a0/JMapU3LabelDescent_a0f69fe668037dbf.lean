import U3CommonEmbeddingWitness
import Q484.Readout.Basis

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

namespace Q484.U3Common

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

theorem u3LabelDescent {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {n : ℕ} (R : E.points) (D : Periods E R n) (N : ℕ) (hN : 0 < N)
    (L : IntermediateField K Ω)
    (a : (Fin n → ZMod N) →+ fieldRows E.total L)
    (ha : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (a v)) =
      periodValue (D.exp.comp D.e.toLinearMap.toAddMonoidHom) N v) :
    (∀ z : fieldRows E.total Ω, N • z = 0 → ∃ y, towerPoints K L Ω E.total y = z) ∧
    (∀ c : fieldRows E.total ℂ, N • c = 0 → ∃ b, towerPoints K Ω ℂ E.total b = c) := by
  letI : NeZero N := ⟨hN.ne'⟩
  have lift (c : fieldRows E.total ℂ) (hc : N • c = 0) :
      ∃ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (a v)) = c := by
    have onto : Function.Surjective (D.exp.comp D.e.toLinearMap.toAddMonoidHom) :=
      D.onto.comp D.e.surjective
    obtain ⟨v,hv⟩ := periodMap_surjective (D.exp.comp D.e.toLinearMap.toAddMonoidHom)
      D.integral N onto c hc
    exact ⟨v,(ha v).trans hv⟩
  constructor
  · intro z hz
    obtain ⟨v,hv⟩ := lift (towerPoints K Ω ℂ E.total z) (by
      rw [← map_nsmul, hz, map_zero])
    exact ⟨a v,complexTower_injective Ω E hv⟩
  · intro c hc
    obtain ⟨v,hv⟩ := lift c hc
    exact ⟨towerPoints K L Ω E.total (a v),hv⟩

end Q484.U3Common
