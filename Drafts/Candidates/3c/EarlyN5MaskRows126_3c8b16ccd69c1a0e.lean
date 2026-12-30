import EarlyN5PassiveMask121
import Q484.Compression.AssembleBox
namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskRows126 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ Q W Λ F : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Q] [DecidableEq Q] [∀ i, NeZero (N * q i)]
    (u : BoxInputs Ξ X D κ (Q × W) k m J d₀ N full q)
    (lab : Λ ≃ (↥full → u.Λ) × Q)
    (fr₀ : W × (Fin k → Fin N) ≃ F) (fr : Ξ → W × (Fin k → Fin N) ≃ F) :
    letI := u.finΛ
    letI := u.decΛ
    let v := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
    ∀ l mask, u.letter l = Sum.inr mask →
    let π := (globalPassiveCol lab fr₀ (RetainedBox full m J)).trans
      (globalPassiveCol lab (fr l) (RetainedBox full m J)).symm
    let ρ := fr₀.trans (fr l).symm
    (u.R * u.U₀ l * u.C).submatrix π π =
      boxAlphabet N (fun s i => spectatorAction (Q × W) (labelAction full m J)
        (fun w => ∑ a, (u.x l s (ρ (w.2,i)).2 (w.1,(ρ (w.2,i)).1) a : ℂ) •
          v (w.1,(ρ (w.2,i)).1) a)) (.inr mask) := by
  letI := u.finΛ
  letI := u.decΛ
  intro v l mask hl π ρ
  have hu := u.U₀_eq l
  dsimp only at hu
  rw [hu, ← Matrix.mul_assoc u.R, ← Matrix.mul_assoc u.R, u.hrc,
    Matrix.one_mul, Matrix.mul_assoc, u.hrc, Matrix.mul_one, hl]
  exact earlyN5PassiveMask121 lab fr₀ fr (labelAction full m J)
    (fun t s i w => ∑ a, (u.x t s i w a : ℂ) • v w a) l mask
end Q484.Compression.BoxInputs
