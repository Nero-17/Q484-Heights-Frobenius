import JV10Path1720

namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout Q484.Compression
open scoped Classical Kronecker
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery105CarriedGrid {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {bound : ℝ} (hb : u.bound ≤ bound) :
    letI := u.finΛ
    letI := u.decΛ
    let T := fun j => u.R * u.data.1 j * u.C
    let Y := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    ∃ i : Matrix Y X ℂ, ∃ p : Matrix X Y ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ bound) ∧ (∀ x y, ‖p x y‖ ≤ bound) ∧
      (u.R * p) * (i * u.C) = 1 ∧
      (∀ a b, (i * u.C) * (T a * T b) * (u.R * p) =
        i * (u.data.1 a * u.data.1 b) * p) ∧
      ∀ w : List Ξ, ((i * u.C) * (w.map T).prod * (u.R * p) -
        repeatedBlock (↥full → Fin (tileRows d₀ (∏ i, q i))) (Matrix.blockDiagonal
          (fun φ => (w.map fun l => u.M l φ).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y - Fintype.card X else 0) + (w.map u.cost).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro T Y
  obtain ⟨i,p,hi,hiB,hpB,h⟩ := u.grid hb
  refine ⟨i,p,hi,hiB,hpB,?_,?_,?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc p, hi, Matrix.one_mul, u.hrc]
  · intro a b
    rw [← pairBack1720 u a b]
    dsimp only [T]
    simp only [Matrix.mul_assoc]
  · intro w
    have recover : u.C * (w.map T).prod * u.R = (w.map u.U₀).prod := by
      dsimp only [T, U₀]
      rw [pathTransport1720 u w, ← Matrix.mul_assoc u.C, ← Matrix.mul_assoc u.C,
        u.hcr, Matrix.one_mul, Matrix.mul_assoc, u.hcr, Matrix.mul_one]
    have grid := h w
    rw [← recover] at grid
    simpa only [Matrix.mul_assoc] using grid

end Q484.Compression.BoxInputs
