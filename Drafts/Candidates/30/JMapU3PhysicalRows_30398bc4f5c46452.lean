import JMapU3TangentRows

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation Matrix
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

theorem u3PhysicalRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
        let y := (N : ℂ)⁻¹ • periodComparison (periodMatrix D.e t) (t D.u)
          ((j.val : ℂ), (fun i => (w i : ℂ)), Matrix.of (fun k i => (S i k : ℂ)))
        y.1 = (j.val : ℂ) / N ∧
        towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total
          (j.val • Q + a (fun i => (w i : ZMod N)))) = D.exp (t.symm y.2.1) ∧
        (∀ i, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total
          (a (fun k => (S i k : ZMod N)))) =
          D.exp (t.symm (fun k => y.2.2 k i))) ∧
        ∀ τ : ℂ, periodComparison (periodMatrix D.e t) (t D.u)
          (τ, -(τ • D.e.symm D.u), scaledPeriod D.e t τ) =
          (τ, 0, τ • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  obtain ⟨al, tw, ext, rows⟩ := u3TangentRows E Ω R D N L ρ Q a h c hc
  refine ⟨al, tw, ext, ?_⟩
  intro j w S t y
  refine ⟨?_, (rows j w S).1, ?_, ?_⟩
  · change (N : ℂ)⁻¹ * (j.val : ℂ) = _
    rw [div_eq_mul_inv, mul_comm]
  · intro i
    exact (rows j w S).2 i
  · intro τ
    rw [← scaledPeriod_marked D.e t τ D.u]
    exact actualPeriod_readout D.e t τ D.u

end Q484.OneEquation
