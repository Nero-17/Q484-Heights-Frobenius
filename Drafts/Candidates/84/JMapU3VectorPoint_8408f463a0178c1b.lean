import JMapU3WeightedPoint
import U10VectorPeriodLabels

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

open Q484.Mixed
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

theorem u3VectorPoint {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ))
    (σ₀ : L →ₐ[ℚ] ℂ) (hσ₀ : σ₀ ∈ reps)
    (rel : ∀ ρ τ : ↥reps, Q484.U3Common.GridRelabel (Q ρ) (Q τ) (a ρ) (a τ))
    (p : FullGrid (Fin n ⊕ Empty) N) :
    let ρ₀ : ↥reps := ⟨σ₀,hσ₀⟩
    let P : vectorPoints E Empty L := (Q ρ₀,0)
    let label := u10VectorLabel E (a ρ₀)
    let z := (gridPoint P label p).val
    ∃! y : ↥reps → FullGrid (Fin n) N,
      y ρ₀ = (p.1,fun i => p.2.1 (.inl i),fun i k => p.2.2 (.inl i) (.inl k)) ∧
      ∀ ρ : ↥reps, U10VectorPeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ) ∧
        (gridPoint (Q ρ) (a ρ) (y ρ)).val =
          (z.1, z.2.1.1, fun i => (z.2.2 (.inl i)).1) := by
  intro ρ₀ P label z
  let v : Fin n → ZMod N := fun i => p.2.1 (.inl i)
  let S : Fin n → Fin n → ZMod N := fun i k => p.2.2 (.inl i) (.inl k)
  have proj : (gridPoint (Q ρ₀) (a ρ₀) (p.1,v,S)).val =
      (z.1, z.2.1.1, fun i => (z.2.2 (.inl i)).1) := by
    simp only [z, gridPoint, P, label, u10VectorLabel, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Prod.fst_add, Prod.fst_nsmul, v, S]
  obtain ⟨y, ⟨base, same⟩, _⟩ :=
    u3WeightedPoint E Ω R D N L reps Q a rows σ₀ hσ₀ rel p.1 v S
  refine ⟨y, ⟨base, ?_⟩, ?_⟩
  · intro ρ
    exact ⟨u10VectorPeriodLabels E Ω R D N L ρ.val (Q ρ) (a ρ) (same ρ).1,
      (same ρ).2.1.trans proj⟩
  · intro w hw
    funext ρ
    apply (rows ρ).2.1.1
    exact Subtype.ext ((hw.2 ρ).2.trans ((same ρ).2.1.trans proj).symm)

end Q484.OneEquation
