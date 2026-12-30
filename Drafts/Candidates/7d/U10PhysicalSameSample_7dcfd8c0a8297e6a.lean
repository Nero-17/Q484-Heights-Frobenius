import Q484.Crystal.ExceptionNeroFirstTangent
import Q484.Stopping.ActualSampling
import Q484.MixedSlots.ThreeShiftInverseBoundsN6

open Q484.Crystal.NeroFirstCopy Q484.MixedSlots Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency true
theorem Q484.Crystal.NeroFirstCopy.u10PhysicalSameSample :
open Filter Q484.Crystal.NeroFirstCopy Q484.Smooth Q484.Tensor Q484.Stopping in
∀ {I J L : Type} [Fintype J] [Field L] [NumberField L] [Algebra L ℂ] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (Ω' : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℂ) (hd : δ ≠ 0)
    (hS : ∀ l, (δ • (Ω' l)⁻¹).det = δ)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (u : J × (Fin k → Fin 2) → L),
    let Y := receiveMatrix e δ (fun l => δ • (Ω' (original w first l))⁻¹)
    let origin := firstA w first A₀ e u
    let h := (tensorMatrix k (physical w first (fun l => δ • (Ω' l)⁻¹) e)).mulVec
      (algebraMap L ℂ ∘ origin)
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (B : ℝ),
      V * Y.transpose = 1 ∧ 1 ≤ B ∧
      (∀ i j, ‖Y.transpose i j‖ ≤ B) ∧ (∀ i j, ‖V i j‖ ≤ B) ∧
      ∀ (M : ℕ → ℕ), Tendsto M atTop atTop →
      ∀ᶠ r in atTop, B ≤ (M r : ℝ) ∧
        ∀ [NeZero (M r ^ k)] (S : AddSubgroup ((Fin k → Fin d) → ZMod (M r ^ k))) [Fintype S],
          sampledBounds h (M r) k (M r ^ k) S →
          ∀ {K : Type} [Field K] [NumberField K] [Algebra L K] [IsScalarTower ℚ L K]
            (σ : K →ₐ[L] ℂ),
            sampledBounds (globalFullTransform (fun _ : Fin k => Y.transpose)
              (fun j => (σ.restrictScalars ℚ) (algebraMap L K (origin j)))) (M r) k (M r ^ k) S ∧
            ∀ γ : K ≃ₐ[L] K,
              sampledBounds (globalFullTransform (fun _ : Fin k => Y.transpose)
                (fun j => (Q484.Quant.orbitEmbedding (σ.restrictScalars ℚ) γ).toRingHom
                  (algebraMap L K (origin j)))) (M r) k (M r ^ k) S := by
  intro I J L _ _ _ _ k d w first e Ω' δ hd hS A₀ u Y origin h
  have tangent := firstTangent w first e (fun l => δ • (Ω' l)⁻¹)
    (fun l => (hS l).trans_ne hd) δ hd A₀ u
  obtain ⟨V, B, hV, hB, hY, hVbound, _⟩ :=
    threeShiftInverseBoundsN6 Y tangent.1
  refine ⟨V, B, hV, hB, hY, hVbound, ?_⟩
  intro M hM
  have grow : Tendsto (fun r => (M r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  filter_upwards [grow.eventually (eventually_ge_atTop B)] with r hr
  refine ⟨hr, ?_⟩
  intro nz S fs sampled K _ _ _ _ σ
  have eqs := tangent.2 (σ.restrictScalars ℚ) (fun z => σ.commutes z)
  constructor
  · rw [eqs.1]
    exact sampled
  · intro γ
    rw [eqs.2 γ]
    exact sampled
