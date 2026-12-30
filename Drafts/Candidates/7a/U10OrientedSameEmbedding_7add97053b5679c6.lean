import Q484.OneEquation.OrientedCost
import Q484.Quant.Galois

theorem Q484.OneEquation.u10OrientedSameEmbedding :
open Filter Q484.Division Q484.Scales Q484.Mixed in
∀ {K L : Type} [Field K] [NumberField K] [Field L]
    [CharZero L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    [IsAlgClosed L] {m : ℕ → ℕ} (r k : ℕ) (F : ℕ → IntermediateField K L)
    [∀ j, NumberField (F j)] [IsScalarTower ℚ K (F r)]
    (i : K) (σ : F r →ₐ[ℚ] ℂ),
    (∀ x : F r, σ x = algebraMap L ℂ (x : L)) →
    σ (algebraMap K (F r) i) = Complex.I →
    (∀ [NeZero (m r ^ k)], ∃ ζ : F r, σ ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
      ζ ^ (m r ^ k) = 1) →
    ∃ τ : F r →ₐ[K] ℂ, τ.restrictScalars ℚ = σ ∧
      τ (algebraMap K (F r) i) = Complex.I ∧
      (∀ [NeZero (m r ^ k)], ∃ ζ : F r, τ ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
        ζ ^ (m r ^ k) = 1) ∧
      ∀ (ψ : F r →ₐ[K] ℂ) (γ : F r ≃ₐ[K] F r),
        Q484.Quant.orbitEmbedding σ γ = ψ.restrictScalars ℚ ↔
          ∀ x : F r, τ (γ x) = ψ x := by
  intro K L _ _ _ _ _ _ _ _ _ m r k F _ _ i σ hσ hor hroot
  let τ : F r →ₐ[K] ℂ := {
    toRingHom := σ.toRingHom
    commutes' := fun x => (hσ (algebraMap K (F r) x)).trans
      (IsScalarTower.algebraMap_apply K L ℂ x).symm }
  refine ⟨τ, AlgHom.ext (fun _ => rfl), hor, hroot, ?_⟩
  intro ψ γ
  constructor
  · intro he x
    exact DFunLike.congr_fun he x
  · intro he
    exact AlgHom.ext he
