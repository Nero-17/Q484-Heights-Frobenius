import EarlyN5GlobalMask128
import EarlyN5ShiftBasis126
import Q484.Compression.Model
namespace Q484.Compression.BoxInputs
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5InstalledStationEqual62 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] 
    (g : GlobalInputs Ξ X D κ W k m J d₀ N full q) :
    let u := earlyN5BoxOfGlobal128 g
    (∀ l, u.U₀ l = g.U₀ l) ∧
    ∀ {E H : Type} (out : Matrix E X ℂ) (input : Matrix X H ℂ)
      (terms : List (ℂ × List Ξ)) (C : Matrix X X ℂ),
      out * (station u.U₀ terms + C) * input =
        out * (station g.U₀ terms + C) * input := by
  intro u
  letI := g.finΛ
  letI := g.decΛ
  obtain ⟨_, _, _, shift, mask⟩ := earlyN5GlobalMask128 g
  have same (l : Ξ) : u.U₀ l = g.U₀ l := by
    cases hl : g.letter l with
    | inl b =>
      exact earlyN5ShiftBasis126 u g l b hl (shift l b hl) (Equiv.refl _)
        (fun _ _ => rfl) (fun _ _ => rfl)
    | inr a =>
      have hu : u.letter l = .inr a := mask l a hl
      rw [u.U₀_eq, g.U₀_eq, hu, hl]
      rfl
  refine ⟨same, ?_⟩
  intro E H out input terms C
  rw [show u.U₀ = g.U₀ from funext same]
end Q484.Compression.BoxInputs
