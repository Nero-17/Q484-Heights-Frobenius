import Q484.Mixed.UniformChart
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

theorem atlasN7SourceDisk {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    {I : Type} [Fintype I] (e : A.variety.left ⟶ space I K)
    (i : I) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ C.U)
    (p : ℕ) (eₚ : (Fin n → M) → E.ambientPoints M) (H r : ℝ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (control : ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] (τ : F →ₐ[K] ℂ)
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
               ∑' m, b m * ∏ k, z k ^ m k) :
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
  intro F _ _ _ τ y N hpos hprime ht hsrc
  have hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U :=
    hV (show y.toMul.left (⊥ : PrimeSpectrum F) ∈ E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) from hsrc)
  refine ⟨hy, ?_⟩
  intro σ
  have hrecv : N • receivingPoints E σ y = 0 := by
    rw [← map_nsmul, ht, map_zero]
  exact control τ y hy σ N hpos hprime hrecv
    ((Q484.Mixed.receiving_chart_iff E e i σ y).mpr hsrc)

#print axioms atlasN7SourceDisk
end Q484.Main
