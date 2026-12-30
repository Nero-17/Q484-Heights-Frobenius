import JMapU3RecoverPerm
import JMapU3LabelDescent
import U10SameLevelWeightedRows

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

namespace Q484.OneEquation

theorem u3RowRecover {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (x : E.points) (m : ℕ)
    (D : Periods E (m • x) n) (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (flat : A.MilneFiniteFlat)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω (m • x) D N L ρ.val (Q ρ) (a ρ))
    (ρ τ : ↥reps) :
    N • Q τ = N • Q ρ ∧ Function.Bijective (gridPoint (Q τ) (a τ)) ∧
    ∃ (w : Fin n → ZMod N) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)),
      ∀ y : ↥reps → FullGrid (Fin n) N,
        (gridPoint (Q τ) (a τ) (y τ)).val = (gridPoint (Q ρ) (a ρ) (y ρ)).val ↔
          y ρ = u3Perm w T (y τ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have same : N • Q τ = N • Q ρ := by
    apply towerPoints_injective K L Ω E.total
    rw [map_nsmul, map_nsmul, (rows τ).1, (rows ρ).1]
  obtain ⟨al,tw,_,hq,ha⟩ := (rows ρ).2.2
  letI : Algebra Ω ℂ := al
  letI : IsScalarTower K Ω ℂ := tw
  have cover := (u3LabelDescent E Ω (m • x) D N hN L (a ρ) ha).1
  obtain ⟨bij,w,T,f,_⟩ := u3RecoverPerm E Ω x m N hN D L flat cover
    (Q ρ) (a ρ) (rows ρ).1 hq ha (Q τ) (a τ) (rows τ).1 (rows τ).2.1
  refine ⟨same, (rows τ).2.1, w, T, ?_⟩
  intro y
  constructor
  · intro he
    apply bij.1
    exact Subtype.ext (he.symm.trans (f (y τ)))
  · intro he
    rw [he]
    exact f (y τ)

end Q484.OneEquation
