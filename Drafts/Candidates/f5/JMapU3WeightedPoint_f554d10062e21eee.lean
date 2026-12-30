import JMapU3SelectedGrid

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

theorem u3WeightedPoint {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    (j : Fin N) (v : Fin n → ZMod N) (S : Fin n → Fin n → ZMod N) :
    let ρ₀ : ↥reps := ⟨σ₀,hσ₀⟩
    ∃! y : ↥reps → FullGrid (Fin n) N, y ρ₀ = (j,v,S) ∧ ∀ ρ : ↥reps,
      U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ) ∧
      (gridPoint (Q ρ) (a ρ) (y ρ)).val =
        (gridPoint (Q ρ₀) (a ρ₀) (j,v,S)).val ∧
      ∃ (w : Fin n → ZMod N) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)),
        a ρ₀ w = Q ρ - Q ρ₀ ∧ (∀ z, a ρ₀ (T z) = a ρ z) ∧
        y ρ = (j,T.symm (v - j.val • w),fun i => T.symm (S i)) := by
  intro ρ₀
  obtain ⟨y, ⟨base, same⟩, unique⟩ :=
    u3SelectedGrid E Ω R D N L reps Q a rows ρ₀ (j,v,S)
  refine ⟨y, ⟨base, ?_⟩, ?_⟩
  · intro ρ
    obtain ⟨w, ⟨hw, T, ht, _, _, back⟩, _⟩ := rel ρ₀ ρ
    refine ⟨(same ρ).1, (same ρ).2, w, T, hw, ht, ?_⟩
    apply (rows ρ).2.1.1
    exact Subtype.ext ((same ρ).2.trans (back j v S).symm)
  · intro z hz
    exact unique z ⟨hz.1, fun ρ => ⟨(hz.2 ρ).1, (hz.2 ρ).2.1⟩⟩

end Q484.OneEquation
