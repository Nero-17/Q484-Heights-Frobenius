import JMapU3PermBridge
import U10SameLevelWeightedRows

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.U3Common
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def u10UniquePerm1229 {I M : Type} [AddCommGroup M] {N : ℕ}
    (Q P : M) (a b : (I → ZMod N) →+ M) : Prop :=
  ∃! w : I → ZMod N, a w = P - Q ∧
    ∃ T : (I → ZMod N) ≃+ (I → ZMod N),
      (∀ v, a (T v) = b v) ∧
      (∀ U : (I → ZMod N) ≃+ (I → ZMod N), (∀ v, a (U v) = b v) → U = T) ∧
      (∀ y, (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val) ∧
      (∀ y, (gridPoint Q a y).val = (gridPoint P b ((u3Perm w T).symm y)).val)

theorem u10PermOfRelabel1229 {I M : Type} [AddCommGroup M] {N : ℕ}
    (Q P : M) (a b : (I → ZMod N) →+ M)
    (bij : Function.Bijective (gridPoint Q a)) (rel : GridRelabel Q P a b) :
    u10UniquePerm1229 Q P a b := by
  have original := rel
  obtain ⟨w,⟨hw,T,act,uniq,fwd,_⟩,uniqueW⟩ := rel
  have rows : ∀ y, (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val := by
    rintro ⟨j,v,S⟩
    exact (fwd j v S).symm
  obtain ⟨_,_,_,_,_,inv⟩ := u3PermBridge Q P a b bij original w T rows
  refine ⟨w,⟨hw,T,act,uniq,rows,inv⟩,?_⟩
  rintro d ⟨hd,U,hU,uU,fw,bw⟩
  exact uniqueW d ⟨hd,U,hU,uU,fun j v S => (fw (j,v,S)).symm,
    fun j v S => (bw (j,v,S)).symm⟩

theorem u10RowPermBridge1229 {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] [Algebra K ℂ]
    (R : E.points) (per : Periods E R n) (N : ℕ) (L : IntermediateField K Ω)
    (reps : Finset (L →ₐ[ℚ] ℂ)) (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (row : ∀ ρ : ↥reps, U10PeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) :
    ∀ ρ τ : ↥reps, u10UniquePerm1229 (Q ρ) (Q τ) (a ρ) (a τ) := by
  intro ρ τ
  exact u10PermOfRelabel1229 (Q ρ) (Q τ) (a ρ) (a τ) (row ρ).2.1 (rel ρ τ)

#print axioms u10RowPermBridge1229
end
end Q484.OneEquation
