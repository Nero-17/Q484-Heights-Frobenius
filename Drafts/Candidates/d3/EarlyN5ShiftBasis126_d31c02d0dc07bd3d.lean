import Q484.Compression.AssembleBox
import Q484.Corners.PhysicalShift

namespace Q484.Compression.BoxInputs
open Q484.Corners Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5ShiftBasis126 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    (g : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    (new : Ξ) (b : Fin k → ℤ) (hl : g.letter new = .inl b)
    (hb : u.letter new = .inl (blockShiftLetter N W b))
    (e : (RetainedBox full m J × (↥full → u.Λ)) ≃ (RetainedBox full m J × (↥full → g.Λ))) :
    letI := u.finΛ
    letI := u.decΛ
    letI := g.finΛ
    letI := g.decΛ
    let π := Equiv.prodCongr (Equiv.prodCongr e (Equiv.refl W)) (Equiv.refl (Fin k → Fin N))
    (∀ x i, u.C x i = g.C x (π i)) →
    (∀ i x, u.R i x = g.R (π i) x) →
    u.data.1 new = g.U₀ new := by
  letI := u.finΛ
  letI := u.decΛ
  letI := g.finΛ
  letI := g.decΛ
  intro π hC hR
  change u.U₀ new = g.U₀ new
  rw [u.U₀_eq, g.U₀_eq, hb, hl]
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv π
  intro i
  rw [hR, Matrix.mul_apply, Matrix.mul_apply]
  refine congrArg (fun z : ℂ => z * g.R (π i) y) ?_
  apply Fintype.sum_equiv π
  intro j
  rw [hC]
  congr 1
  by_cases h : j.1.1 = i.1.1 <;>
    simp [boxAlphabet, blockAlphabet, blockShiftLetter, Matrix.one_apply,
      Matrix.submatrix_apply, π, Prod.ext_iff, h]
  intro h₁ h₂
  exact (h (Prod.ext h₁ h₂)).elim

end Q484.Compression.BoxInputs
