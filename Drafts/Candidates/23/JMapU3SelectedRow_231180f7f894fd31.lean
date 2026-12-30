import U10SameLevelWeightedRows

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

theorem u3SelectedRow {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ))
    (j : Fin N) (Y : fieldRows E.total L) (T : Fin n → fieldRows E.total L)
    (hy : N • towerPoints K L Ω E.total Y =
      j.val • restrictPoints E.total (fieldPointArrow K Ω) R)
    (ht : ∀ i, N • T i = 0) :
    ∃! y : ↥reps → FullGrid (Fin n) N, ∀ ρ : ↥reps,
      U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ) ∧
      (gridPoint (Q ρ) (a ρ) (y ρ)).val = (j, Y, T) := by
  have mult (ρ : ↥reps) : N • Y = j.val • (N • Q ρ) := by
    apply towerPoints_injective K L Ω E.total
    rw [map_nsmul, map_nsmul, map_nsmul, (rows ρ).1, hy]
  let row (ρ : ↥reps) : GridPoints (Fin n) N (Q ρ) := ⟨(j,Y,T), mult ρ, ht⟩
  choose y ey using fun ρ : ↥reps => (rows ρ).2.1.2 (row ρ)
  refine ⟨y, fun ρ => ⟨rows ρ, congrArg Subtype.val (ey ρ)⟩, ?_⟩
  intro z hz
  funext ρ
  apply (rows ρ).2.1.1
  rw [ey ρ]
  exact Subtype.ext (hz ρ).2

end Q484.OneEquation
