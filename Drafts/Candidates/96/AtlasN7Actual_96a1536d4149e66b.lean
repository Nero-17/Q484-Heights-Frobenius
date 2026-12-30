import Q484.Main.JetControl
import Q484.AddChange.Torsion

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Spread Q484.Readout Q484.Arch Q484.TangentBase Q484.Division
open Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem atlasN7Actual {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    (params : E.parameters (Fin n)) (good : chartGood params)
    (eₚ : (Fin n → M) → E.ambientPoints M)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (p : ℕ) [Fact p.Prime] [CompleteSpace M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M]
    (hc : E.goodParameters params)
    (he : ContinuousAt eₚ 0) (he0 : eₚ 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → M) × (Fin n → M)), eₚ (z.1 + z.2) = eₚ z.1 + eₚ z.2)
    (hd : HasFDerivAt (E.ambientCoord params ∘ eₚ) (ContinuousLinearMap.id M (Fin n → M)) 0)
    (han : AnalyticAt M (E.ambientCoord params ∘ eₚ) 0)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hU : IsAffineOpen C.U)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) C.coord))
    {I : Type} [Fintype I] (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (hproj : e ≫ projection I K = A.variety.hom)
    (i : I) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ C.U)
    (c : ℝ) (hcpos : 0 < c) :
    ∃ H r : ℝ, 0 < H ∧ 0 < r ∧ r ≤ 1 ∧
    ∀ (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)),
      SectionDirectionsL (E := E) C params good D →
    ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] (τ : F →ₐ[K] ℂ)
      (y : E.ambientPoints F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
      (σ : F →ₐ[K] M) (a : MaxChart e (E.project _ (receivingPoints E σ y)))
      (N : ℕ), ¬ p ∣ N → N • receivingPoints E σ y = 0 → c ≤ ‖a.coord i‖ →
      ∃ hm : ∀ z : Fin n → M, ‖z‖ ≤ r →
          (receivingPoints E σ y + eₚ z).toMul.left (⊥ : PrimeSpectrum M) ∈ C.U,
      ∀ j, let b := fun m => σ (sectionJet C D y hy (C.coord j) m);
           (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ H * (1/2 : ℝ) ^ (∑ k, m k)) ∧
           ∀ z : Fin n → M, ∀ hz : ‖z‖ ≤ r,
             Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
             sectionValue C.U (C.coord j) (receivingPoints E σ y + eₚ z).toMul.left (hm z hz) =
               ∑' m, b m * ∏ k, z k ^ m k := by
  obtain ⟨H,hH,bound⟩ := Q484.AddChange.torsion_bounds E e hproj i C.U hV C.coord p M c hcpos
  obtain ⟨δ,hδ,hδ1,_,series⟩ :=
    jetControl_exists E params good eₚ C H p hc he he0 ha hd han hexp hU gen hH
  refine ⟨H,δ/2,hH,half_pos hδ,(half_le_self hδ.le).trans hδ1,?_⟩
  intro D hD F _ _ _ τ y hy σ a N hN ht hlo
  obtain ⟨hb,hB⟩ := bound (receivingPoints E σ y) a N hN ht hlo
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

#print axioms atlasN7Actual
end Q484.Main
