import Q484.Compression.GlobalTangentBound

namespace Q484.Compression
open Q484.Smooth Q484.Readout Q484.Tensor Q484.Corners
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskPhysical96 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) (s : Finset (Fin k)) (hl : u.letter l = .inr s)
    (Θ : Matrix X X ℂ) (H : ↥full → Fin n₀ → ℂ) (P E U A : ℝ)
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hx : ∀ i w a, ‖(u.x l s i w a : ℂ)‖ ≤ U)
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
    let z := fun p : Λ₀ × W₀ × (Fin k → Fin N) =>
      let y := b (p.1,p.2.1)
      (∑ a, (u.x l s p.2.2 y.2 a : ℂ) • v y.2 a) y.1
    let K := J + full.card * (m-1)
    let changed := u.C.submatrix id e *
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun j => Complex.exp (z p).1 * expWeight j)
          (phaseLinear (z p).2)))) * u.R.submatrix e id
    let err := (Fintype.card κ : ℝ) * (U * (n₀ * (A * E)))
    let L := max 1 ((Fintype.card κ : ℝ) * (U * P))
    ∀ x y, ‖Θ x y - (Θ + changed - u.U₀ l) x y‖ ≤
      (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
        u.a₁ * u.b₁ * ((1 : ℝ) * K * (max 1 ((Fintype.card σ : ℝ) * (L+err)))^K * err) := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z K changed err L x y
  have ht : ∀ w a j, ‖gridLabelB full u.B₀ j (u.Δ w a j) -
      gridLabelB full H j (u.Δ w a j)‖ ≤ (n₀ : ℝ) * (A * E) := by
    intro w a j
    change ‖(∑ i, (u.Δ w a j i : ℂ) * u.B₀ j i) -
      ∑ i, (u.Δ w a j i : ℂ) * H j i‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul (hΔ w a j i) (hd j i) (norm_nonneg _) hA)
    simpa only [← mul_sub, norm_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using h
  rw [Matrix.sub_apply, Matrix.add_apply, show Θ x y -
    (Θ x y + changed x y - u.U₀ l x y) = u.U₀ l x y - changed x y by abel]
  exact u.tangent_bound b l s hl H P ((n₀ : ℝ) * (A * E)) U
    (by positivity) hU hx ht hc hz hp x y

end Q484.Compression
