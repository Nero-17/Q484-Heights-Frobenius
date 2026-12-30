import U10RowLinearBridge1229
import JMapU3WeightedPoint

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open Q484.TangentBase Q484.Spread Q484.OneEquation
open scoped CategoryTheory.MonObj Classical

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

namespace Q484.OneEquation

theorem u3WeightedLinear {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    ∃! y : ↥reps → FullGrid (Fin n) N, y ρ₀ = (j,v,S) ∧
      (∀ ρ : ↥reps, (gridPoint (Q ρ) (a ρ) (y ρ)).val =
        (gridPoint (Q ρ₀) (a ρ₀) (j,v,S)).val) ∧
      ∀ ρ τ : ↥reps, ∃! w : Fin n → ZMod N, a ρ w = Q τ - Q ρ ∧
        ∃ T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N),
          (∀ z, a ρ (T z) = a τ z) ∧
          (∀ U : (Fin n → ZMod N) ≃+ (Fin n → ZMod N),
            (∀ z, a ρ (U z) = a τ z) → U = T) ∧
          let e := u3ResidueGrid1229 (Fin n) N
          let f := u3LinearChange1229 w T
          y ρ = u3Perm w T (y τ) ∧ y τ = (u3Perm w T).symm (y ρ) ∧
          y ρ = e.symm (f (e (y τ))) ∧ y τ = e.symm (f.symm (e (y ρ))) := by
  intro ρ₀
  obtain ⟨y, ⟨base, same⟩, _⟩ := u3WeightedPoint E Ω R D N L reps Q a rows σ₀ hσ₀ rel j v S
  have linear := u10RowLinearBridge1229 E Ω R D N L reps Q a rows rel
  refine ⟨y, ⟨base, fun ρ => (same ρ).2.1, ?_⟩, ?_⟩
  · intro ρ τ
    obtain ⟨w, ⟨hw,T,act,uniq,fw,bw,lin⟩, _⟩ := linear ρ τ
    have eq := (same ρ).2.1.trans (same τ).2.1.symm
    refine ⟨w, ⟨hw,T,act,uniq,?_⟩, ?_⟩
    · exact ⟨(rows ρ).2.1.1 (Subtype.ext (eq.trans (fw (y τ)))),
        (rows τ).2.1.1 (Subtype.ext (eq.symm.trans (bw (y ρ)))),
        (rows ρ).2.1.1 (Subtype.ext (eq.trans (lin.1 (y τ)))),
        (rows τ).2.1.1 (Subtype.ext (eq.symm.trans (lin.2 (y ρ))))⟩
    · rintro d ⟨hd,_⟩
      have hgrid : gridPoint (Q ρ) (a ρ) (j,d,S) = gridPoint (Q ρ) (a ρ) (j,w,S) := by
        apply Subtype.ext
        simp only [gridPoint,hd,hw]
      exact congrArg (fun z : FullGrid (Fin n) N => z.2.1) ((rows ρ).2.1.1 hgrid)
  · intro z hz
    funext ρ
    apply (rows ρ).2.1.1
    exact Subtype.ext ((hz.2.1 ρ).trans (same ρ).2.1.symm)

end Q484.OneEquation
