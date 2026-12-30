import U10SameLevelCharacterGrid
import Q484.CompareFull.ReceivePlaces
import Q484.CompareFull.ReceiveWeight
import Q484.Division.IntegralNorm

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main
open Matrix Q484.U3Common Q484.Scales Q484.MovingCompare
open NumberField IsDedekindDomain Q484.CompareFull Q484.Criterion
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

section
variable {K : Type} [Field K] [NumberField K] (L : Type) [Field L] [NumberField L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]

def U10Receiving : Prop :=
  let places := primesOverFinset v₀ (𝓞 L)
  let Kv := receiveField L p v₀
  let embed := fun v => algebraMap L (Kv v)
  let prime := vPrime (F:=L) (NeZero.ne v₀)
  places.Nonempty ∧ (∀ v ∈ places, v.IsMaximal) ∧
    (∀ v ∈ places, v.LiesOver v₀) ∧
    (∀ v, DenseRange (embed v)) ∧
    (∀ v, IsUltrametricDist (Kv v)) ∧ (∀ v, CompleteSpace (Kv v)) ∧
    (∀ v, (prime v).asIdeal = v.val) ∧
    (∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation L x ≤ 1) ∧
    (∀ v ∈ places, v ≠ ⊥) ∧ (∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)})) ∧
    (∀ v, ‖embed v (p : L)‖ = (p : ℝ)⁻¹) ∧
    (∀ v, ∀ z : 𝓞 L, ‖embed v (algebraMap (𝓞 L) L z)‖ ≤ 1) ∧
    (∀ v, ∀ z : 𝓞 L, z ∉ v.val → ‖embed v (algebraMap (𝓞 L) L z)‖ = 1) ∧
    1 / (Module.finrank ℚ K : ℝ) ≤ ∑ v ∈ places,
      (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
        (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ L : ℝ)

theorem u10Receiving : U10Receiving L p v₀ := by
  obtain ⟨ne,maximal,nz,aboveP,weight⟩ := receivePlaces L p v₀
  refine ⟨ne,maximal,fun v hv => ((mem_primesOverFinset_iff (NeZero.ne v₀) (𝓞 L)).mp hv).2,
    receive_dense L p v₀,fun v => receive_ultrametric L p v₀ v,fun v => ?_,
    fun v => rfl,receive_compatible L p v₀,nz,aboveP,receive_norm L p v₀,
    fun v => Q484.Division.integral_norm_le_one (algebraMap L (receiveField L p v₀ v)),
    receive_unit L p v₀,weight⟩
  change CompleteSpace (receiveField L p v₀ v)
  infer_instance
end

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]

def U10PeriodRow [Algebra K ℂ] (R : E.points) (per : Periods E R n)
    (N : ℕ) (L : IntermediateField K Ω) (ρ : L →ₐ[ℚ] ℂ)
    (Q : fieldRows E.total L) (a : (Fin n → ZMod N) →+ fieldRows E.total L) : Prop :=
  N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
  Function.Bijective (gridPoint Q a) ∧
  ∃ _al : Algebra Ω ℂ, ∃ _tw : IsScalarTower K Ω ℂ,
    (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = ρ z) ∧
    towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) =
      per.exp ((N : ℂ)⁻¹ • per.u) ∧
    ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (a v)) =
      periodValue (per.exp.comp per.e.toLinearMap.toAddMonoidHom) N v

end
end Q484.OneEquation
