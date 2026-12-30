import EarlyN5MaskResidual129

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskSubtract130 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (w : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {Y H K : Type} [Fintype Y] [Field K] (τ : K →+* ℂ) (Z : Ξ → Matrix X X K)
    (old l : Ξ) (hid : w.data.1 old = (Z l).map τ)
    (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (M : H → Matrix Y Y ℂ)
    (h' h₀ : H) (R r₁ : ℕ) (hR : 0 < R)
    (hr : R^18 * (V * M h₀ * A - w.U₀ l).rank ≤ Fintype.card X)
    (hZ : ((Z l).map τ - V * M h' * A).rank ≤ r₁) :
    letI := w.finΛ
    letI := w.decΛ
    let E := V * M h' * A - V * M h₀ * A
    ((Z l).map τ - E - w.U₀ l).rank ≤ r₁ + Fintype.card X / R^18 ∧
    (w.R * ((Z l).map τ - E) * w.C - w.R * w.U₀ l * w.C).rank ≤
      r₁ + Fintype.card X / R^18 := by
  letI := w.finΛ
  letI := w.decΛ
  intro E
  obtain ⟨L, he, hL, hc, _⟩ := earlyN5MaskResidual129 w old l V A M h' h₀ R r₁ hR hr
    (by rw [hid]; exact hZ)
  rw [hid, Matrix.mul_sub, Matrix.sub_mul] at he
  have h : (Z l).map τ - E - w.U₀ l = L := by
    change (Z l).map τ - E - w.data.1 l = L
    rw [he]
    unfold E
    abel
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, h]
  exact ⟨hL, hc⟩

end Q484.Compression.BoxInputs
