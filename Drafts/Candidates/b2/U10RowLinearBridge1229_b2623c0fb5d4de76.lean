import U10RowPermBridge1229
import U3LinearRowsOfPerm1229

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.U3Common
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem u10RowLinearBridge1229 {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] [Algebra K ℂ]
    (R : E.points) (per : Periods E R n) (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (reps : Finset (L →ₐ[ℚ] ℂ)) (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (row : ∀ ρ : ↥reps, U10PeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) :
    ∀ ρ τ : ↥reps, ∃! w : Fin n → ZMod N, a ρ w = Q τ - Q ρ ∧
      ∃ T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N),
        (∀ v, a ρ (T v) = a τ v) ∧
        (∀ U : (Fin n → ZMod N) ≃+ (Fin n → ZMod N),
          (∀ v, a ρ (U v) = a τ v) → U = T) ∧
        (∀ y, (gridPoint (Q τ) (a τ) y).val =
          (gridPoint (Q ρ) (a ρ) (u3Perm w T y)).val) ∧
        (∀ y, (gridPoint (Q ρ) (a ρ) y).val =
          (gridPoint (Q τ) (a τ) ((u3Perm w T).symm y)).val) ∧
        let e := u3ResidueGrid1229 (Fin n) N
        let f := u3LinearChange1229 w T
        (∀ y, (gridPoint (Q τ) (a τ) y).val =
          (gridPoint (Q ρ) (a ρ) (e.symm (f (e y)))).val) ∧
        (∀ y, (gridPoint (Q ρ) (a ρ) y).val =
          (gridPoint (Q τ) (a τ) (e.symm (f.symm (e y)))).val) := by
  intro ρ τ
  have h := u10RowPermBridge1229 E Ω R per N L reps Q a row rel ρ τ
  unfold u10UniquePerm1229 at h
  obtain ⟨w, ⟨hw, T, act, uniq, fw, bw⟩, uniqueW⟩ := h
  refine ⟨w, ⟨hw, T, act, uniq, fw, bw, ?_⟩, ?_⟩
  · exact u3LinearRowsOfPerm1229 (Q ρ) (Q τ) (a ρ) (a τ) w T fw bw
  · rintro d ⟨hd, U, hU, uU, df, db, _⟩
    exact uniqueW d ⟨hd, U, hU, uU, df, db⟩

#print axioms u10RowLinearBridge1229
end
end Q484.OneEquation
