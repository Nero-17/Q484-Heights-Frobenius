import EarlyN5CouplingLetter51
import EarlyN5PassiveRows58
namespace Q484.Corners
open Q484.Smooth Q484.Compression Q484.Readout Q484.Tensor
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem earlyN5VaryingCoupling64 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (l : Ξ) (s : Finset (Fin k)) (hl : u.letter l = .inr s) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
    let v := fun w a => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a)
    let z := fun p : Λ₀ × W₀ × (Fin k → Fin N) =>
      let y := b (p.1,p.2.1)
      (∑ a, (u.x l s p.2.2 y.2 a : ℂ) • v y.2 a) y.1
    let Y := RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)
    let phaseBlock := fun p => retainedMatrix full m J (polyMul
        (phaseCoupling (J + full.card * (m-1)) (fun j => Complex.exp (z p).1 * expWeight j)
          (phaseLinear (z p).2)))
    ∀ (V : Matrix X Y ℂ) (A : Matrix Y X ℂ)
      (left right actual : (Λ₀ × W₀ × (Fin k → Fin N)) →
        Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ)
      (R L₁ d Tpartial : ℕ) (scale : ℝ),
      u.C.submatrix id e = V * Matrix.blockDiagonal left →
      u.R.submatrix e id = Matrix.blockDiagonal right * A →
      0 < (fullᶜ).card → (fullᶜ).card ≤ k * L₁ * d →
      full.card * (m-1) ≤ Tpartial →
      (∀ p (i j : RetainedBox full m J), blockDegree fullᶜ i.val.val + full.card * (m-1) < J →
        actual p i j = (left p * phaseBlock p * right p) i j) →
      0 < J → 1 ≤ scale → scale ≤ (R : ℝ) →
      R^18 * (k * L₁ * d * Tpartial) ≤ J →
      ∀ {I : Type} [Fintype I] (axis : I ≃ X) (P Q : Matrix I I ℂ),
        P.reindex axis axis = V * Matrix.blockDiagonal actual * A →
        Q.reindex axis axis = u.U₀ l →
        ((P - Q).rank : ℝ) ≤ (1 / scale^18) * (Fintype.card I : ℝ) := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z Y phaseBlock V A left right actual R L₁ d Tpartial scale
    hL hD hd dim width inner hJ hs hr budget
  obtain ⟨bad, layers, support, _⟩ := earlyN5PassiveRows58 full m J Tpartial k L₁ d
    hd dim width actual left phaseBlock right inner
  exact earlyN5CouplingLetter51 u b l s hl V A (Matrix.blockDiagonal left)
    (Matrix.blockDiagonal right) (Matrix.blockDiagonal actual) R hL hD
    bad L₁ d Tpartial scale hJ hs hr budget layers support

end Q484.Corners
