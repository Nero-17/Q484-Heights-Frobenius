import U10SameLevelWeightedRows
import Q484.OneEquation.GroundReceiver
import Q484.ReceivingFull.ClosurePlaces
import Q484.General.PolynomialH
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
open Q484.Signed MvPolynomial
variable {K F : Type} [Field K] [NumberField K] [NontriviallyNormedField F]
    [CharZero F] [Algebra K F] [IsScalarTower ℚ K F] [CompleteSpace F]
    [IsAlgClosed F] [IsUltrametricDist F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    {Vars : Type} (Γp : Vars → F)
    (mem : ∀ i, Γp i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K F)))
    (k : ℕ) {d : ℕ} (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K))
    (e : Fin d → K) (f : MvPolynomial Vars K) (a : Vars → K)

def U10TrueTensorAt : Prop :=
  let Kv := receiveField L p v₀
  let embed := fun v => algebraMap L (Kv v)
  ∃ ρ : ∀ v, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K F)) →+* Kv v,
    (∀ v, Isometry (ρ v)) ∧
    (∀ v z, ρ v (groundMap p (IsScalarTower.toAlgHom ℚ K F) z) =
      embed v (algebraMap K L z)) ∧
    let point := fun v i => ρ v ⟨Γp i,mem i⟩
    ∃ (τ : ↥(primesOverFinset v₀ (𝓞 L)) → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F),
      (∀ v, Isometry (lift v)) ∧
      (∀ v z, lift v (embed v z) = τ v z) ∧
      (∀ v, lift v ∘ point v = Γp) ∧
      (∀ v z, lift v (ρ v z) = z.val) ∧
      (∀ v y, ‖lift v y‖ = ‖y‖) ∧
      (∀ v i, ‖point v i‖ = ‖Γp i‖) ∧
      (∀ v (P : MvPolynomial Vars L), lift v (eval (point v) (MvPolynomial.map (embed v) P)) =
        eval₂Hom (τ v).toRingHom Γp P) ∧
      (∀ v (P : MvPolynomial Vars L), ‖eval (point v) (MvPolynomial.map (embed v) P)‖ =
        ‖eval₂Hom (τ v).toRingHom Γp P‖) ∧
      (∀ v (P : MvPolynomial Vars K), lift v (eval (point v)
        (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) P))) =
          eval₂Hom (algebraMap K F) Γp P) ∧
      ∀ v j, eval (point v) (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L)
        (Q484.General.polynomialH k matrix e f a j))) =
          embed v (algebraMap K L (pureCoordinates k e j))

end
end
end Q484.OneEquation
