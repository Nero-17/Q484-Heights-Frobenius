import Q484.Readout.ActualLevel
import Q484.Upper.RegisterOrbitRoot
import Q484.Upper.SamplingOrbit

namespace Q484.Readout
set_option maxHeartbeats 4000000

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Quant Q484.Upper Q484.Smooth Q484.Stopping Matrix
open scoped CategoryTheory.MonObj

theorem u3SameRootSamplingColumn :
open CategoryTheory AlgebraicGeometry Q484.Readout Q484.Geometry Q484.Main Q484.Quant Q484.Upper Q484.Smooth Q484.Stopping Matrix in
open scoped CategoryTheory.MonObj in
∀ {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] [IsAlgClosed Ω]
    {A : AbelianVariety K} {I : Type} [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] (E : VectorExtension A)
    (L : IntermediateField K Ω) [NumberField L] (hroot : ∀ z : Ω, z ^ N = 1 → z ∈ L)
    (Q : fieldRows E.total L) (label : (I → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hfixed : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q),
    ∃ ζ : L, IsPrimitiveRoot ζ N ∧ towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
    ∀ g : L ≃ₐ[K] L, ∃ κ : (ZMod N)ˣ, g ζ = ζ ^ (κ : ZMod N).val ∧
    (conjugateEmbedding K L Ω g).toRingHom = (orbitEmbedding (towerEmbedding L) g).toRingHom ∧
    let ρ := globalLetter label hi ho Q hfixed
    ∀ {σ Λ F : Type} [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    {n m k : ℕ} (full : Finset σ)
    (f : ↥full → (Fin n → Fin N) → F) (hf : Function.Injective (fun i r => f r i))
    (U : Matrix (↥full → Fin m × Λ) (↥full → F) ℂ)
    (v : ↥full → Λ → Fin n → ZMod N) (H : ↥full → Fin n → ℂ)
    (hcol : ∀ y i, U y (jointIndex f hf i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H r p) (y r).1)
    (a : Fin k → (Letter I → ZMod N) →ₗ[ZMod N] ZMod N)
    (w : ↥full → Λ → (Fin k → Letter I) → ZMod N) (T : ↥full → (Fin k → Letter I) → ℂ)
    (lift : Fin k → Letter I → ℤ) (e : Fin n ≃ (Fin k → Letter I))
    (i : Fin n → Fin N)
    (hv : ∀ r j p, v r j p =
      ((κ ^ (1 - (k : ℤ))) • (orderedTensor (ZMod N) (Letter I) k (ρ g) (w r j))) (e p))
    (hx : ∀ p, ((i p).val : ZMod N) = (orbitProduct ρ κ g a lift (e p) : ZMod N))
    (ht : ∀ r, (∑ p, ((i p).val : ℂ) * H r p) =
      ∑ p, (orbitProduct ρ κ g a lift p : ℂ) * T r p)
    (y : ↥full → Fin m × Λ),
    U y (jointIndex f hf i) =
      ∏ r : ↥full, conjugateEmbedding K L Ω g (ζ ^ (frequencyPair a (w r (y r).2)).val) *
        characterJet m (∑ p, (orbitProduct ρ κ g a lift p : ℂ) * T r p) (y r).1 := by
  intro K Ω _ _ _ _ _ _ _ _ _ A I _ _ N _ E L _ hroot Q label hi ho hfixed
  obtain ⟨ζ, hp, hz, _⟩ := levelRoot L N hroot
  refine ⟨ζ, hp, hz, ?_⟩
  intro g
  obtain ⟨he, κ, hg, _⟩ := (registerOrbitRoot L ζ hp hz).2.2 g
  refine ⟨κ, hg, he, ?_⟩
  dsimp only
  intro σ Λ F _ _ _ _ n m k full f hf U v H hcol a w T lift e i hv hx ht y
  exact samplingOrbitColumn full f hf U v H hcol L ζ hp.pow_eq_one hz
    (globalLetter label hi ho Q hfixed) g κ hg a w T lift e i hv hx ht y

end Q484.Readout
