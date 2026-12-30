import EarlyN5MaskPhysical96
import Q484.CompareFull.ExpandAlphabet

namespace Q484.Compression
open Q484.Smooth Q484.Readout Q484.Tensor Q484.Corners Q484.CompareFull
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskRight98 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : UnitSign → Ξ) (mask : UnitSign → Finset (Fin k))
    (hl : ∀ a, u.letter (l a) = .inr (mask a))
    (right : UnitSign → Matrix X X ℂ) (H : ↥full → Fin n₀ → ℂ) (P E U A : ℝ)
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hx : ∀ a i w j, ‖(u.x (l a) (mask a) i w j : ℂ)‖ ≤ U)
    (hΔ : ∀ w a j i, ‖(u.Δ w a j i : ℂ)‖ ≤ A)
    (hd : ∀ j i, ‖u.B₀ j i - H j i‖ ≤ E)
    (hc : ∀ w a, (u.scalar w a).re = 0)
    (hz : ∀ w a j, ‖gridLabelB full H j (u.Δ w a j)‖ ≤ P)
    (hp : ∀ w a j, j ∈ fullᶜ → ‖u.proper w a j‖ ≤ P) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
    let v := fun w a => atomPhase full (gridLabelA full u.v₀) (gridLabelB full H)
      (u.Δ w a) (u.proper w a) (u.scalar w a)
    let z := fun a (p : Λ₀ × W₀ × (Fin k → Fin N)) =>
      let y := b (p.1,p.2.1)
      (∑ j, (u.x (l a) (mask a) p.2.2 y.2 j : ℂ) • v y.2 j) y.1
    let K := J + full.card * (m-1)
    let changed := fun a => u.C.submatrix id e *
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun j => Complex.exp (z a p).1 * expWeight j)
          (phaseLinear (z a p).2)))) * u.R.submatrix e id
    let D₁ := (Fintype.card κ : ℝ) * (U * (n₀ * A))
    let L := max 1 ((Fintype.card κ : ℝ) * (U * P))
    let sensitivity := (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
      u.a₁ * u.b₁ * ((1 : ℝ) * K * (max 1 ((Fintype.card σ : ℝ) * (L+D₁*E)))^K * D₁)
    let changedRight := fun a => right a + changed a - u.U₀ (l a)
    ∀ s : Finset (Fin k), let a := rawSign s
    changedRight a = right a + changed a - u.U₀ (l a) ∧
    ∀ i j, ‖changed a i j - u.U₀ (l a) i j‖ ≤ sensitivity * E := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z K changed D₁ L sensitivity changedRight s a
  refine ⟨rfl, ?_⟩
  intro i j
  have h := earlyN5MaskPhysical96 u b (l a) (mask a) (hl a) (right a) H P E U A
    hE hU hA (hx a) hΔ hd hc hz hp i j
  rw [norm_sub_rev]
  have eq : u.U₀ (l a) i j - changed a i j =
      right a i j - (right a + changed a - u.U₀ (l a)) i j := by
    rw [Matrix.sub_apply, Matrix.add_apply]
    abel
  rw [eq]
  refine h.trans ?_
  dsimp only [sensitivity, D₁, K, L]
  simp only [mul_assoc, le_refl]

end Q484.Compression
