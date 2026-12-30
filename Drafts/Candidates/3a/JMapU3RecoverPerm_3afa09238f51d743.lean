import ShiftU3
import U3CommonEmbeddingWitness

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout
open Q484.TangentBase Q484.Spread Q484.Division Q484.Main
open scoped CategoryTheory.MonObj

namespace Q484.U3Common

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

theorem u3RecoverPerm {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {n : ℕ} (x : E.points) (m N : ℕ) (hN : 0 < N)
    (D : Periods E (m • x) n) (L : IntermediateField K Ω)
    (flat : A.MilneFiniteFlat)
    (cover : ∀ z : fieldRows E.total Ω, N • z = 0 →
      ∃ y, towerPoints K L Ω E.total y = z)
    (Q : fieldRows E.total L) (a : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hQ : N • towerPoints K L Ω E.total Q =
      restrictPoints E.total (fieldPointArrow K Ω) (m • x))
    (hq : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) =
      D.exp ((N : ℂ)⁻¹ • D.u))
    (ha : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (a v)) =
      periodValue (D.exp.comp D.e.toLinearMap.toAddMonoidHom) N v)
    (P : fieldRows E.total L) (b : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hP : N • towerPoints K L Ω E.total P =
      restrictPoints E.total (fieldPointArrow K Ω) (m • x))
    (hb : Function.Bijective (gridPoint P b)) :
    Function.Bijective (gridPoint Q a) ∧
    ∃ (w : Fin n → ZMod N) (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)),
      (∀ y, (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val) ∧
      (∀ y, (gridPoint Q a y).val = (gridPoint P b ((u3Perm w T).symm y)).val) := by
  have hu := D.value.trans (complexTower_extend Ω E (m • x)).symm
  obtain ⟨Q₀, a₀, _, eqQ, eqA, bij, changeBasis⟩ :=
    u3Labels E x m N hN (towerPoints K Ω ℂ E.total) (complexTower_injective Ω E)
      D.e D.exp D.onto D.integral D.u hu cover
      (complex_torsion_of_milne Ω E flat N hN) ⟨Q,hQ⟩
  have sameQ : Q₀ = Q := towerPoints_injective K L Ω E.total
    (complexTower_injective Ω E (eqQ.trans hq.symm))
  have sameA : a₀ = a := by
    apply AddMonoidHom.ext
    intro v
    exact towerPoints_injective K L Ω E.total
      (complexTower_injective Ω E ((eqA v).trans (ha v).symm))
  subst Q₀
  subst a₀
  have same : N • P = N • Q := by
    apply towerPoints_injective K L Ω E.total
    rw [map_nsmul,map_nsmul,hP,hQ]
  let j : Fin N := ⟨0,hN⟩
  have ib : Function.Injective b := by
    intro v u e
    have eq : gridPoint P b (j,v,0) = gridPoint P b (j,u,0) := by
      apply Subtype.ext
      simp only [gridPoint,e]
    exact congrArg (fun y : FullGrid (Fin n) N => y.2.1) (hb.1 eq)
  have ob : ∀ z, N • z = 0 → ∃ v, b v = z := by
    intro z hz
    let row : GridPoints (Fin n) N P := ⟨(j,z,0), by
      change N • z = (0 : ℕ) • (N • P)
      rw [hz,zero_smul], by intro i; exact smul_zero N⟩
    obtain ⟨⟨k,v,S⟩,he⟩ := hb.2 row
    have hk : k = j := congrArg (fun t : GridPoints (Fin n) N P => t.val.1) he
    have hv : k.val • P + b v = z := congrArg (fun t : GridPoints (Fin n) N P => t.val.2.1) he
    subst k
    exact ⟨v,by simpa [j] using hv⟩
  obtain ⟨w,T,h⟩ := changeBasis P same b ib ob
  have f (y : FullGrid (Fin n) N) :
      (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val := by
    rcases y with ⟨k,v,S⟩
    exact Prod.ext rfl (Prod.ext (h k v S).1 (funext (h k v S).2))
  refine ⟨bij,w,T,f,fun y => ?_⟩
  exact (congrArg (fun z => (gridPoint Q a z).val)
    ((u3Perm w T).apply_symm_apply y).symm).trans (f _).symm

end Q484.U3Common
