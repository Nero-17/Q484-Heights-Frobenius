import EarlyN5PassiveMask121
import EarlyN5CopiedReadout58
import Q484.Compression.LocalShift

namespace Q484.Compression
open Q484.Smooth
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000

theorem earlyN5MaskCopied59
    {A L Q Λ F W T V P Y E H S : Type} {k N : ℕ} [NeZero N]
    [Fintype A] [Fintype L] [Fintype Q] [Fintype W]
    [DecidableEq A] [DecidableEq L] [DecidableEq Q] [DecidableEq W]
    [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y] [Fintype E] [Fintype H]
    (lab : Λ ≃ L × Q)
    (fr₀ : W × (Fin k → Fin N) ≃ F) (fr : T → W × (Fin k → Fin N) ≃ F)
    (G : V → Matrix (A × L) (A × L) ℂ)
    (x : T → Finset (Fin k) → (Fin k → Fin N) → Q × W → V)
    (mask : T → Finset (Fin k)) (b : S → Fin k → ℤ) :
    let X := ((A × L) × (Q × W)) × (Fin k → Fin N)
    let old := fun t => (Q484.Compression.boxAlphabet N
      (fun s i => Q484.Compression.spectatorAction (Q × W) G (x t s i)) (.inr (mask t))).submatrix
      ((Q484.Smooth.globalPassiveCol lab fr₀ A).trans (Q484.Smooth.globalPassiveCol lab (fr t) A).symm)
      ((Q484.Smooth.globalPassiveCol lab fr₀ A).trans (Q484.Smooth.globalPassiveCol lab (fr t) A).symm)
    let fresh := fun t => let ρ := fr₀.trans (fr t).symm
      Q484.Compression.boxAlphabet N (fun s i => Q484.Compression.spectatorAction (Q × W) G
        (fun w => x t s (ρ (w.2,i)).2 (w.1,(ρ (w.2,i)).1))) (.inr (mask t))
    ∀ (U R : S → Matrix (P × X) (P × X) ℂ)
      (i : Matrix Y (P × X) ℂ) (p : Matrix (P × X) Y ℂ), p * i = 1 →
    ∀ (Z : T ⊕ S → Matrix Y Y ℂ) (cost : T ⊕ S → ℕ)
      (terms : List (ℂ × List (T ⊕ S))) (C : Matrix (P × X) (P × X) ℂ)
      (D : Matrix Y Y ℂ) (out : Matrix E Y ℂ) (input : Matrix Y H ℂ),
    let B := Sum.elim (fun t => Q484.Compression.registerShift P (old t)) U
    let M := Sum.elim (fun t => Q484.Compression.registerShift P (fresh t)) R
    let freq := Sum.elim (fun _ : T => (0 : Fin k → ℤ)) b
    (∀ s, (U s - R s).rank ≤ Fintype.card P * (Fintype.card X * ∑ j, (b s j).natAbs) / N) →
    (∀ l, (i * M l * p - Z l).rank ≤ cost l) →
    (out * (i * (Q484.Compression.station B terms + C) * p) * input -
      out * (Q484.Compression.station Z terms + D) * input).rank ≤
      ((terms.map fun t => if t.2.isEmpty then Fintype.card Y - Fintype.card (P × X) else 0).sum +
        (terms.map fun t => (t.2.map fun l =>
          Fintype.card P * (Fintype.card X * ∑ j, (freq l j).natAbs) / N + cost l).sum).sum) +
      (i * C * p - D).rank := by
  intro X old fresh U R i p hp Z cost terms C D out input B M freq physical grid
  refine earlyN5CopiedReadout58 i p hp B M Z terms C D out input N k freq cost ?_ grid
  intro l
  cases l with
  | inr s => exact physical s
  | inl t =>
    have h : old t = fresh t := earlyN5PassiveMask121 lab fr₀ fr G x t (mask t)
    have he : B (.inl t) = M (.inl t) := congrArg (registerShift P) h
    rw [he, sub_self, Matrix.rank_zero]
    exact Nat.zero_le _

end Q484.Compression
