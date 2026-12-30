import JMapU3LabelDescent
import JMapU3MixedDescent

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.U3Common
open scoped CategoryTheory.MonObj Classical

namespace Q484.OneEquation

set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

theorem u3ComplexDescent {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ} (R : E.points) (D : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)
    (roots : ∀ z : Ω, z ^ N = 1 → z ∈ L)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R D N L ρ.val (Q ρ) (a ρ))
    (ρ τ : ↥reps) :
    ∃ _al : Algebra Ω ℂ, ∃ _tw : IsScalarTower K Ω ℂ,
      (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = ρ.val z) ∧
      ∀ (j : ℕ) (Y : fieldRows E.total ℂ),
        N • Y = j • restrictPoints E.total (fieldPointArrow K ℂ) R →
        ∀ (I : Type) (z : I → Ω), (∀ i, z i ^ N = 1) →
        ∃! p : fieldRows E.total L × (I → L),
          towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total p.1) = Y ∧
          (∀ i, (p.2 i : Ω) = z i) ∧
          (∃ v, p.1 = j • Q ρ + a ρ v) ∧ (∃ w, p.1 = j • Q τ + a τ w) := by
  obtain ⟨al,tw,ext,_,ha⟩ := (rows ρ).2.2
  letI : Algebra Ω ℂ := al
  letI : IsScalarTower K Ω ℂ := tw
  refine ⟨al,tw,ext,?_⟩
  intro j Y hy I z hz
  have lift := (u3LabelDescent E Ω R D N (Nat.pos_of_ne_zero (NeZero.ne N)) L (a ρ) ha).2
  have ht : N • (Y - j • towerPoints K Ω ℂ E.total
      (towerPoints K L Ω E.total (Q ρ))) = 0 := by
    rw [smul_sub,smul_comm N j,← map_nsmul,(rows ρ).1,complexTower_extend,hy,sub_self]
  obtain ⟨b,hb⟩ := lift _ ht
  let X := b + j • towerPoints K L Ω E.total (Q ρ)
  have hx : towerPoints K Ω ℂ E.total X = Y := by
    unfold X
    rw [map_add,map_nsmul,hb,sub_add_cancel]
  have hm : N • X = j • restrictPoints E.total (fieldPointArrow K Ω) R := by
    apply complexTower_injective Ω E
    rw [map_nsmul,map_nsmul,hx,complexTower_extend,hy]
  obtain ⟨p,⟨hp,rest⟩,uniq⟩ := u3MixedDescent E Ω R D N L roots reps Q a rows ρ τ j X hm z hz
  refine ⟨p,⟨?_,rest⟩,?_⟩
  · rw [hp,hx]
  · intro q hq
    exact uniq q ⟨complexTower_injective Ω E (hq.1.trans hx.symm),hq.2⟩

end Q484.OneEquation
