import U10SameLevelWeightedRows
import Q484.Readout.TangentRow
import Q484.TangentBase.Basis

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation Matrix
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

theorem u3TangentRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω) (ρ : L →ₐ[ℚ] ℂ)
    (Q : fieldRows E.total L) (a : (Fin n → ZMod N) →+ fieldRows E.total L)
    (h : U10PeriodRow E Ω R D N L ρ Q a)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) :
    ∃ _al : Algebra Ω ℂ, ∃ _tw : IsScalarTower K Ω ℂ,
      (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = ρ z) ∧
      ∀ (j : Fin N) (w : Fin n → ℤ) (S : Fin n → Fin n → ℤ),
        let t := baseCoordinates ℂ c hc
        towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total
          (j.val • Q + a (fun i => (w i : ZMod N)))) =
          D.exp (t.symm ((N : ℂ)⁻¹ • ((j.val : ℂ) • t D.u +
            periodMatrix D.e t *ᵥ (fun i => (w i : ℂ))))) ∧
        ∀ i, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total
          (a (fun k => (S i k : ZMod N)))) =
          D.exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix D.e t *ᵥ (fun k => (S i k : ℂ))))) := by
  obtain ⟨al, tw, ext, hq, ha⟩ := h.2.2
  refine ⟨al, tw, ext, ?_⟩
  intro j w S
  exact tangent_row (N := N)
    ((towerPoints K Ω ℂ E.total).comp (towerPoints K L Ω E.total))
    D.e D.exp D.integral D.u Q hq a ha (baseCoordinates ℂ c hc) j.val w S

end Q484.OneEquation
