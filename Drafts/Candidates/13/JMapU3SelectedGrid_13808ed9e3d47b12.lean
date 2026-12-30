import JMapU3SelectedRow

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

theorem u3SelectedGrid {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ))
    (ρ₀ : ↥reps) (x : FullGrid (Fin n) N) :
    let p := gridPoint (Q ρ₀) (a ρ₀) x
    ∃! y : ↥reps → FullGrid (Fin n) N, y ρ₀ = x ∧ ∀ ρ : ↥reps,
      U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ) ∧
      (gridPoint (Q ρ) (a ρ) (y ρ)).val = p.val := by
  intro p
  have hy : N • towerPoints K L Ω E.total p.val.2.1 =
      p.val.1.val • restrictPoints E.total (fieldPointArrow K Ω) R := by
    rw [← map_nsmul, p.property.1, map_nsmul, map_nsmul, (rows ρ₀).1]
  obtain ⟨y, ey, unique⟩ := u3SelectedRow E Ω R D N L reps Q a rows
    p.val.1 p.val.2.1 p.val.2.2 hy p.property.2
  refine ⟨y, ⟨?_, ey⟩, fun z hz => unique z hz.2⟩
  apply (rows ρ₀).2.1.1
  exact Subtype.ext (ey ρ₀).2

end Q484.OneEquation
