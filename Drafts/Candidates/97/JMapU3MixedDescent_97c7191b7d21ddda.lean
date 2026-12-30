import U10SameLevelWeightedRows
import Q484.Readout.Basis

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

theorem u3MixedDescent {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (roots : ∀ z : Ω, z ^ N = 1 → z ∈ L)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ))
    (ρ τ : ↥reps) (j : ℕ) (Y : fieldRows E.total Ω)
    (hy : N • Y = j • restrictPoints E.total (fieldPointArrow K Ω) R)
    {I : Type} (z : I → Ω) (hz : ∀ i, z i ^ N = 1) :
    ∃! p : fieldRows E.total L × (I → L),
      towerPoints K L Ω E.total p.1 = Y ∧
      (∀ i, (p.2 i : Ω) = z i) ∧
      (∃ v, p.1 = j • Q ρ + a ρ v) ∧ (∃ w, p.1 = j • Q τ + a τ w) := by
  have rep (σ : ↥reps) : ∃ v, towerPoints K L Ω E.total (j • Q σ + a σ v) = Y := by
    obtain ⟨hq, _, al, tw, _, _, ha⟩ := rows σ
    letI : Algebra Ω ℂ := al
    letI : IsScalarTower K Ω ℂ := tw
    have ht : N • (Y - j • towerPoints K L Ω E.total (Q σ)) = 0 := by
      rw [smul_sub, smul_comm N j, hq, hy, sub_self]
    have onto : Function.Surjective (D.exp.comp D.e.toLinearMap.toAddMonoidHom) :=
      D.onto.comp D.e.surjective
    obtain ⟨v,hv⟩ := periodMap_surjective (D.exp.comp D.e.toLinearMap.toAddMonoidHom)
      D.integral N onto (towerPoints K Ω ℂ E.total
        (Y - j • towerPoints K L Ω E.total (Q σ))) (by rw [← map_nsmul,ht,map_zero])
    have hv' := complexTower_injective Ω E ((ha v).trans hv)
    exact ⟨v, by rw [map_add,map_nsmul,hv',add_comm,sub_add_cancel]⟩
  obtain ⟨v,hv⟩ := rep ρ
  obtain ⟨w,hw⟩ := rep τ
  refine ⟨(j • Q ρ + a ρ v, fun i => ⟨z i, roots _ (hz i)⟩),
    ⟨hv,fun _ => rfl,⟨v,rfl⟩,⟨w,towerPoints_injective K L Ω E.total (hv.trans hw.symm)⟩⟩,?_⟩
  intro p hp
  exact Prod.ext (towerPoints_injective K L Ω E.total (hp.1.trans hv.symm))
    (funext fun i => Subtype.ext (hp.2.1 i))

end Q484.OneEquation
