import JMapU3PhysicalRows
import Q484.Readout.ConjugateTower
import Q484.Readout.ArchRowHeight

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation Matrix
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

theorem u3ArchPhysical {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω) (ρ : L →ₐ[ℚ] ℂ)
    (Q : fieldRows E.total L) (a : (Fin n → ZMod N) →+ fieldRows E.total L)
    (h : U10PeriodRow E Ω R D N L ρ Q a)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) :
    ∃ _al : Algebra Ω ℂ, ∃ _tw : IsScalarTower K Ω ℂ, ∃ ψ : L →ₐ[K] ℂ,
      (∀ z : L, ψ z = ρ z) ∧
      (∀ P : fieldRows E.total L, archPoints E ψ P =
        towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total P)) ∧
      ∀ (j : Fin N) (w : Fin n → ℤ) (S : Fin n → Fin n → ℤ),
        let t := baseCoordinates ℂ c hc
        let y := (N : ℂ)⁻¹ • periodComparison (periodMatrix D.e t) (t D.u)
          ((j.val : ℂ), (fun i => (w i : ℂ)), Matrix.of (fun k i => (S i k : ℂ)))
        y.1 = (j.val : ℂ) / N ∧
        archPoints E ψ (j.val • Q + a (fun i => (w i : ZMod N))) =
          D.exp (t.symm y.2.1) ∧
        (∀ i, archPoints E ψ (a (fun k => (S i k : ZMod N))) =
          D.exp (t.symm (fun k => y.2.2 k i))) ∧
        ∀ τ : ℂ, periodComparison (periodMatrix D.e t) (t D.u)
          (τ, -(τ • D.e.symm D.u), scaledPeriod D.e t τ) =
          (τ, 0, τ • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  obtain ⟨al, tw, ext, rows⟩ := u3PhysicalRows E Ω R D N L ρ Q a h c hc
  letI : Algebra Ω ℂ := al
  letI : IsScalarTower K Ω ℂ := tw
  let ψ := conjugateEmbedding K L Ω (1 : L ≃ₐ[K] L)
  have same (P : fieldRows E.total L) : archPoints E ψ P =
      towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total P) := by
    have eq := conjugateTower K L Ω E.total (1 : L ≃ₐ[K] L) P
    rw [one_smul] at eq
    exact eq.symm
  refine ⟨al, tw, ψ, fun z => ext z, same, ?_⟩
  intro j w S t y
  obtain ⟨hx, hy, hs, hm⟩ := rows j w S
  refine ⟨hx, (same _).trans hy, ?_, hm⟩
  intro i
  exact (same _).trans (hs i)

end Q484.OneEquation
