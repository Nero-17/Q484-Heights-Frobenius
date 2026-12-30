import Q484.Compression.AssembleBox

namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5RepeatedGrid60
    {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)
    {bound : ℝ} (hb : u.bound ≤ bound) :
    let Y := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    let Z := fun l : Ξ => repeatedBlock (↥full → Fin (tileRows d₀ (∏ i, q i)))
      (Matrix.blockDiagonal (fun φ => u.M l φ))
    ∃ i : Matrix Y X ℂ, ∃ p : Matrix X Y ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ bound) ∧ (∀ x y, ‖p x y‖ ≤ bound) ∧
      ∀ l : Ξ, (i * u.U₀ l * p - Z l).rank ≤ u.cost l := by
  intro Y Z
  obtain ⟨i, p, hp, hi, hcoord, hr⟩ := u.grid hb
  refine ⟨i, p, hp, hi, hcoord, ?_⟩
  intro l
  simpa [Z] using hr [l]

end Q484.Compression.BoxInputs
