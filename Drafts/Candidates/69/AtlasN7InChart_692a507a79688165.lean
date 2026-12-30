import Q484.Main.JetControl
import Q484.AddBounds.Fixed
import Q484.Geometry.LocalExp

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Spread Q484.Readout Q484.Arch Q484.TangentBase Q484.Division
open Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem atlasN7InChart {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
      (y : E.ambientPoints F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
      (σ : F →ₐ[K] M)
      (N : ℕ), 0 < N → ¬ p ∣ N → N • receivingPoints E σ y = 0 →
      inChart ((E.project _ (receivingPoints E σ y)).toMul.left ≫ e) i →
      ∃ hm : ∀ z : Fin n → M, ‖z‖ ≤ r →
          (receivingPoints E σ y + eₚ z).toMul.left (⊥ : PrimeSpectrum M) ∈ C.U,
      ∀ j, let b := fun m => σ (sectionJet C D y hy (C.coord j) m);
           (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ H * (1/2 : ℝ) ^ (∑ k, m k)) ∧
           ∀ z : Fin n → M, ∀ hz : ‖z‖ ≤ r,
             Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
             sectionValue C.U (C.coord j) (receivingPoints E σ y + eₚ z).toMul.left (hm z hz) =
               ∑' m, b m * ∏ k, z k ^ m k := by
  obtain ⟨eₚ,he,he0,ha,hd,han⟩ := E.local_exp p M params hc
  obtain ⟨H,hH,bound⟩ :=
    Q484.AddBounds.fixed_receiving E e hproj i C.U hV C.coord p M cor dense
  have good : chartGood params := hc
  obtain ⟨δ,hδ,hδ1,hadd,series⟩ :=
    jetControl_exists E params good eₚ C H p hc he he0 ha hd (han params) hexp hU gen hH
  have hhalf := half_le_self hδ.le
  refine ⟨eₚ,he,he0,hd,han params,H,δ/2,hH,half_pos hδ,hhalf.trans hδ1,
    fun x y hx hy => hadd x y (hx.trans hhalf) (hy.trans hhalf),?_⟩
  intro D hD F _ _ _ τ y hy σ N hpos hN ht hi
  obtain ⟨hb,hB⟩ := bound (receivingPoints E σ y) N hpos hN ht hi
  have hv : ∀ j, ‖σ (sectionValue C.U (C.coord j) y.toMul.left hy)‖ ≤ H := by
    intro j
    have eq : ambientEval C.U (receivingPoints E σ y).toMul hb (C.coord j) =
        σ (sectionValue C.U (C.coord j) y.toMul.left hy) :=
      sectionValue_embedding σ.toRingHom C.U (C.coord j) y.toMul.left hy
    exact (congrArg norm eq.symm).le.trans (hB j)
  obtain ⟨hm,hseries⟩ := series D hD τ y hy σ hv
  refine ⟨fun z hz => hm z (hz.trans (half_le_self hδ.le)),?_⟩
  intro j
  obtain ⟨hbnd,hval⟩ := hseries j
  refine ⟨fun m => ?_,fun z hz => hval z (hz.trans (half_le_self hδ.le))⟩
  rw [show δ/2 = δ * (1/2) by ring, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbnd m) (by positivity)

#print axioms atlasN7InChart
end Q484.Main
