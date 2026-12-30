import Q484.Compression.AssembleGlobal
import Q484.Compression.AssembleBox
namespace Q484.Compression
open Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 8192
variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
variable {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)]
variable (g : GlobalInputs Ξ X D κ W k m J d₀ N full q)

noncomputable def earlyN5GlobalBox53 : BoxInputs Ξ X D κ W k m J d₀ N full q where
  Λ := g.Λ
  finΛ := g.finΛ
  decΛ := g.decΛ
  H := g.H
  finH := g.finH
  e := g.e
  p₀ := g.p₀
  j₀ := g.j₀
  x := g.x
  v₀ := g.v₀
  B₀ := g.B₀
  rep := g.rep
  he := g.he
  Δ := g.Δ
  proper := g.proper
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
  hr₁ := g.hr₁
  scalar := fun w a _ => g.scalar w a
  letter := fun l => Sum.map (blockShiftLetter N W) id (g.letter l)

theorem earlyN5SelectedMask53 {count : ℕ}
    (tag : Fin count → Bool → Ξ) (mask : Fin count → Bool → Finset (Fin k))
    (htag : ∀ j b, g.letter (tag j b) = .inr (mask j b))
    (j : Fin count) (b : Bool) :
    (earlyN5GlobalBox53 g).letter (tag j b) = .inr (mask j b) ∧
    (∀ w a (t : ↥full → g.Λ),
      (earlyN5GlobalBox53 g).scalar w a (fun i => (g.e (t i)).1) = g.scalar w a) ∧
    (earlyN5GlobalBox53 g).U₀ (tag j b) = g.U₀ (tag j b) := by
  have hl : (earlyN5GlobalBox53 g).letter (tag j b) = .inr (mask j b) := by
    change Sum.map (blockShiftLetter N W) id (g.letter (tag j b)) = _
    rw [htag]
    rfl
  refine ⟨hl, fun _ _ _ => rfl, ?_⟩
  rw [BoxInputs.U₀_eq, GlobalInputs.U₀_eq]
  dsimp only
  rw [hl, htag]
  rfl
end Q484.Compression
