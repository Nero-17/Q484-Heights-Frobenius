import Q484.Compression.AssembleBox
import Q484.Corners.PhysicalShift

namespace Q484.Compression.BoxInputs
open Q484.Corners Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable def earlyN5BoxOfGlobal128 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] 
    (g : GlobalInputs Ξ X D κ W k m J d₀ N full q)
    : BoxInputs Ξ X D κ W k m J d₀ N full q :=
  letI := g.finΛ
  letI := g.decΛ
  letI := g.finH
  { Λ := g.Λ
    finΛ := g.finΛ
    decΛ := g.decΛ
    H := g.H
    finH := g.finH
    e := g.e
    p₀ := g.p₀
    j₀ := g.j₀
    letter := fun j => Sum.map (blockShiftLetter N W) id (g.letter j)
    x := g.x
    v₀ := g.v₀
    B₀ := g.B₀
    rep := g.rep
    he := g.he
    Δ := g.Δ
    proper := g.proper
    scalar := fun w a _ => g.scalar w a
    hq := g.hq
    hsize := g.hsize
    hm := g.hm
    base := g.base
    L₀ := g.L₀
    ε := g.ε
    hL := g.hL
    hε := g.hε
    hbnd := g.hbnd
    hgap := g.hgap
    C := g.C
    R := g.R
    hrc := g.hrc
    hcr := g.hcr
    a₁ := g.a₁
    b₁ := g.b₁
    hc₁ := g.hc₁
    hr₁ := g.hr₁ }

theorem earlyN5GlobalMask128 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] 
    (g : GlobalInputs Ξ X D κ W k m J d₀ N full q) :
    (earlyN5BoxOfGlobal128 g).C = g.C ∧
    (earlyN5BoxOfGlobal128 g).R = g.R ∧
    (∀ w a t, (earlyN5BoxOfGlobal128 g).scalar w a t = g.scalar w a) ∧
    (∀ j b, g.letter j = .inl b →
      (earlyN5BoxOfGlobal128 g).letter j = .inl (blockShiftLetter N W b)) ∧
    (∀ j mask, g.letter j = .inr mask →
      (earlyN5BoxOfGlobal128 g).letter j = .inr mask) := by
  refine ⟨rfl, rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro j b h
    change Sum.map (blockShiftLetter N W) id (g.letter j) = _
    rw [h] <;> rfl
  · intro j mask h
    change Sum.map (blockShiftLetter N W) id (g.letter j) = _
    rw [h] <;> rfl

end Q484.Compression.BoxInputs
