import U3CommonEmbeddingWitness
import Q484.Readout.AnalyticRows

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open scoped CategoryTheory.MonObj

namespace Q484.U3Common

theorem compatiblePeriodRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (h : Compatible E Ω R D N L) (τ : L →ₐ[K] ℂ) :
    ∃ _a : Algebra Ω ℂ, ∃ _h : IsScalarTower K Ω ℂ,
    (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = τ z) ∧
    ∃ (Q : fieldRows E.total L) (a : (Fin n → ZMod N) →+ fieldRows E.total L),
      N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
      Function.Bijective (gridPoint Q a) ∧
      ∀ (j : Fin N) (v : Fin n → ZMod N) (S : Fin n → Fin n → ZMod N),
        towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (j.val • Q + a v)) =
          D.exp (((j.val : ℂ) / N) • D.u + D.e (periodFraction N (fun i => ((v i).val : ℤ)))) ∧
        ∀ i, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (a (S i))) =
          D.exp (D.e (periodFraction N (fun k => ((S i k).val : ℤ)))) := by
  obtain ⟨aΩ, hΩ, ext, Q, a, hQ, hq, ha, bij⟩ := h τ
  refine ⟨aΩ, hΩ, ext, Q, a, hQ, bij, ?_⟩
  intro j v S
  exact ⟨period_row_value ((towerPoints K Ω ℂ E.total).comp (towerPoints K L Ω E.total))
    D.exp D.e D.u Q hq a ha j.val v, fun i => ha (S i)⟩

end Q484.U3Common
