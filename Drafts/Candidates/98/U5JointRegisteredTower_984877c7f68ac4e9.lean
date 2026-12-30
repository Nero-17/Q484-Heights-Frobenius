import U5RegisterJointStage
import Q484.Main.RegisterFourTests
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Main Q484.Compression Q484.Corners
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


open Q484.MovingCompare IsDedekindDomain
open scoped Fin.CommRing


open Q484.FourierCut Q484.Tubes Q484.Stopping
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false

theorem u5JointToPhysical (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ)
    (α : ℝ)
    (joint : u5RegisterJointData (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E R₀ params good period mark aux α) :
    registerPhysicalData (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E R₀ params good period mark aux α := by
  unfold registerPhysicalData
  intro t g l h
  obtain ⟨D₁,hD,cc,d₀,hd,run⟩ := joint
  refine ⟨D₁,hD,cc,d₀,hd,?_⟩
  filter_upwards [run] with b₀ hb
  intro T hT s C₀ hC
  filter_upwards [hb T hT C₀ hC] with j hj
  intro R N P Wmax side β
  obtain ⟨hN,rest⟩ := hj
  refine ⟨hN,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,models⟩ := rest
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  refine ⟨ζ,hζ,hτ,?_⟩
  intro I r m₁ idx coord active S hm₁
  obtain ⟨χ₀,hinjχ,A,box,runA⟩ := models idx coord active S hm₁
  unfold registerPhysicalResult
  intro β' R' J' N' L' cutoff' δ d' G e' Ξ' P₂ F₁ M h' q hq P₀ X
  refine ⟨χ₀,hinjχ,A,box,?_⟩
  intro hcard
  obtain ⟨words,physical⟩ := runA hcard
  refine ⟨?_,physical⟩
  intro a ha budget
  obtain ⟨corr,hrank,all⟩ := words a ha
  refine ⟨corr,hrank,?_⟩
  intro n' l' x digits hlen
  exact (all (n' := n') (l' := l') x digits hlen).1

end Q484.PositiveSection

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct NumberField Fin.CommRing
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra

open Q484.PositiveSection Q484.Local Q484.Division
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Q484.MovingCompare Q484.Smooth Q484.FourierCut Q484.Tubes
open IsDedekindDomain
include ac nf in
theorem u5JointRegisteredTower [IsAlgClosed M] [IsUltrametricDist M]
    (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun r : ℤ =>
      pointSupport A.variety (r • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ) [Fact p.Prime]
    (eₚ : (Fin n → M) → E.ambientPoints M) (vₚ : Fin n → M)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J) (H : ℝ)
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (F : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    [IsClosedImmersion F] (hf : F ≫ projection Idx K = A.variety.hom)
    (hi₀ : F ⁻¹ᵁ U K i₀ ≠ ⊥) (hne : Nonempty (F ⁻¹ᵁ U K i₀))
    (hC : C.U = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K i₀))
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (data : selectedTowerBound (Ω := Ω) E R params good exp basis f p eₚ vₚ C H) :
    registeredTower (Ω := Ω) E R params good exp basis f p eₚ vₚ C H := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  unfold registeredTower
  intro V t τ power k d b
  obtain ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,_⟩ := data
  letI : ∀ r, FiniteDimensional K (L r) := hfin
  letI : ∀ r, Normal K (L r) := hnorm
  letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := enum
  have prime := (selected_bounds h).mono fun r hr =>
    (mt ((Fact.out : p.Prime).dvd_of_dvd_pow (n := k)) hr.2)
  have disc := grow.mono fun r hr => hr.2
  let Z := Q484.Division.divisionBoundConstant K S
  let z := k * (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + 1)
  have boxes := register_box_stage E eₚ vₚ C H i hiC R params good e exp hexp onto u
    (fun r => degree b r (j r)) scales p hn place heq rows bost F i₀ hf hi₀ hne hC
    count hggk hpos hk hdim fw (by simpa only [Fintype.card_fin] using size) prime
    Z z disc (by positivity : 0 < 1/(b:ℝ)) roots sampling
  have joint := u5RegisterJointStage E eₚ vₚ C H i hiC R params good e exp hexp onto u
    (fun r => degree b r (j r)) scales p hn place heq rows bost F i₀ hf hi₀ hne hC
    count hggk hpos hk hdim fw (by simpa only [Fintype.card_fin] using size) prime
    Z z disc (by positivity : 0 < 1/(b:ℝ)) roots sampling
  have phys := u5JointToPhysical E R params good e u (fun r => degree b r (j r))
    (1/(b:ℝ)) joint
  have prob := register_selected E R params good e u i hiC hk (d := d) rfl le_rfl h
    planes fw L Q Z z label B hB disc phys
  refine ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,boxes,?_⟩
  exact register_four_tests E R hdense cd rfl h hb (fun r => ↥(L r)) Q label B hB hdata prob
    (lt_of_lt_of_le (by decide : 0 < 2) hk) hτ hU.ne_zero f a c _ (pow_ne_zero _ hU.ne_zero) ha read hN

end Q484.Main
