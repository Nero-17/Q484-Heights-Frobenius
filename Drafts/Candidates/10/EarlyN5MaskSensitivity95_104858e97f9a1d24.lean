import Q484.Compression.PhysicalPhaseError

namespace Q484.Compression
open Q484.Smooth
open scoped Classical
set_option maxHeartbeats 3000000

theorem earlyN5MaskSensitivity95 {σ T I : Type} [Fintype σ] [DecidableEq σ]
    [Fintype T] [DecidableEq T] {n s k : ℕ} (full : Finset σ) (m J : ℕ)
    (C : Fin (n*s) × Bool → Matrix I (RetainedBox full m J × T) ℂ)
    (R : Fin (n*s) × Bool → Matrix (RetainedBox full m J × T) I ℂ)
    (Θ : Fin (n*s) × Bool → Finset (Fin k) → Matrix I I ℂ)
    (z : Bool → Fin (n*s) × Bool → Finset (Fin k) → T → ℂ × (σ → ℂ))
    (a b B L D E : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hL : 1 ≤ L) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hC : ∀ t i j, ‖C t i j‖ ≤ a) (hR : ∀ t i j, ‖R t i j‖ ≤ b)
    (hc : ∀ t u p, ‖Complex.exp (z false t u p).1‖ ≤ B)
    (heq : ∀ t u p, (z true t u p).1 = (z false t u p).1)
    (hz : ∀ c t u p i, ‖(z c t u p).2 i‖ ≤ L)
    (he : ∀ t u p i, ‖(z true t u p).2 i - (z false t u p).2 i‖ ≤ D * E) :
    let K := J + full.card * (m-1)
    let ideal := fun c t u => C t *
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun j => Complex.exp (z c t u p).1 * expWeight j)
          (phaseLinear (z c t u p).2)))) * R t
    let sensitivity := (Fintype.card (RetainedBox full m J × T) : ℝ)^2 * a * b *
      (B * K * (max 1 ((Fintype.card σ : ℝ) * L))^K) * D
    0 ≤ sensitivity ∧
    (∀ t u i j, ‖ideal true t u i j - ideal false t u i j‖ ≤ sensitivity * E) ∧
    ∀ t u i j, ‖Θ t u i j - (Θ t u + ideal true t u - ideal false t u) i j‖ ≤
      sensitivity * E := by
  intro K ideal sensitivity
  have bound : ∀ t u i j, ‖ideal true t u i j - ideal false t u i j‖ ≤ sensitivity * E := by
    intro t u i j
    have h := physical_phase_error full m J (C t) (R t) (z false t u) (z true t u)
      a b B L (D * E) (hC t) (hR t) hB hL (mul_nonneg hD hE) (hc t u)
      (heq t u) (hz false t u) (hz true t u) (he t u) i j
    refine h.trans ?_
    dsimp only [sensitivity, K]
    simp only [mul_assoc, le_refl]
  refine ⟨by unfold sensitivity; positivity, bound, ?_⟩
  intro t u i j
  rw [Matrix.sub_apply, Matrix.add_apply, norm_sub_rev,
    show Θ t u i j + ideal true t u i j - ideal false t u i j - Θ t u i j =
      ideal true t u i j - ideal false t u i j by abel]
  exact bound t u i j

end Q484.Compression
