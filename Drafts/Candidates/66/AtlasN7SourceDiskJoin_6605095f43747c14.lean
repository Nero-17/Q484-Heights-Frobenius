import AtlasN7InChart
import AtlasN7SourceDisk

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Spread Q484.Readout Q484.Arch Q484.TangentBase Q484.Division
open Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem atlasN7SourceDiskJoin {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    (params : E.parameters (Fin n)) (hc : E.goodParameters params)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (p : ℕ) [Fact p.Prime] [CompleteSpace M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M]
    [IsAlgClosed M]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hU : IsAffineOpen C.U)
    (gen : Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,C.U) J _ _ (Q484.Geometry.sectionAlgebra (A := E.total) C.U) C.coord))
    {I : Type} [Fintype I] (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (hproj : e ≫ projection I K = A.variety.hom)
    (i : I) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ C.U)
    (cor : corpetModel) (dense : Dense {z : M | IsAlgebraic ℚ_[p] z}) :
    ∃ eₚ : (Fin n → M) → E.ambientPoints M, @ContinuousAt _ _ _ (Q484.Geometry.VectorExtension.ambientTopology (L := M) E) eₚ 0 ∧ eₚ 0 = 0 ∧
      HasFDerivAt (E.ambientCoord params ∘ eₚ) (ContinuousLinearMap.id M (Fin n → M)) 0 ∧
      AnalyticAt M (E.ambientCoord params ∘ eₚ) 0 ∧
    ∃ H r : ℝ, 0 < H ∧ 0 < r ∧ r ≤ 1 ∧
      (∀ x y : Fin n → M, ‖x‖ ≤ r → ‖y‖ ≤ r → eₚ (x + y) = eₚ x + eₚ y) ∧
    ∀ (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)),
      Q484.Readout.SectionDirectionsL (E := E) C params hc D →
    ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] (τ : F →ₐ[K] ℂ)
      (y : E.ambientPoints F) (N : ℕ), 0 < N → ¬ p ∣ N → N • y = 0 →
      ((projectAmbient E F y).toMul.left ≫ e) (⊥ : PrimeSpectrum F) ∈ U K i →
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∀ σ : F →ₐ[K] M,
      ∃ hm : ∀ z : Fin n → M, ‖z‖ ≤ r →
          (receivingPoints E σ y + eₚ z).toMul.left (⊥ : PrimeSpectrum M) ∈ C.U,
      ∀ j, let b := fun m => σ (sectionJet C D y hy (C.coord j) m);
           (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ H * (1/2 : ℝ) ^ (∑ k, m k)) ∧
           ∀ z : Fin n → M, ∀ hz : ‖z‖ ≤ r,
             Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
             sectionValue C.U (C.coord j) (receivingPoints E σ y + eₚ z).toMul.left (hm z hz) =
               ∑' m, b m * ∏ k, z k ^ m k := by
  obtain ⟨eₚ, he, he0, hd, han, H, r, hH, hr, hr1, hadd, control⟩ :=
    atlasN7InChart (M := M) E params hc C p hexp hU gen e hproj i hV cor dense
  refine ⟨eₚ, he, he0, hd, han, H, r, hH, hr, hr1, hadd, ?_⟩
  intro D hD
  exact atlasN7SourceDisk E C e i hV p eₚ H r D (control D hD)

#print axioms atlasN7SourceDiskJoin
end Q484.Main
