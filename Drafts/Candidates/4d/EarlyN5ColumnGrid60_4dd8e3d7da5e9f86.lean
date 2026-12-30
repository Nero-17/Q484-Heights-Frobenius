import Q484.Compression.AssembleBox
namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5ColumnGrid60 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    (M : Ξ → Matrix X X ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let v := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
    let blocks := fun l => boxAlphabet N (fun s i => spectatorAction W (labelAction full m J)
      (fun w => ∑ a, (u.x l s i w a : ℂ) • v w a)) (u.letter l)
    (∀ l x y, (∑ z, M l x z * u.C z y) = ∑ j, u.C x j * blocks l j y) →
    (∀ l, u.U₀ l = M l) ∧
    ∀ (Y : Type) [Fintype Y] (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)
      (Z : Ξ → Matrix Y Y ℂ),
      (∀ l, (i * u.U₀ l * p - Z l).rank ≤ u.cost l) →
      ∀ l, (i * M l * p - Z l).rank ≤ u.cost l := by
  letI := u.finΛ
  letI := u.decΛ
  intro v blocks hcol
  have same (l : Ξ) : u.U₀ l = M l := by
    have hc : M l * u.C = u.C * blocks l := by
      apply Matrix.ext
      intro x y
      simpa only [Matrix.mul_apply] using hcol l x y
    calc
      u.U₀ l = u.C * blocks l * u.R := u.U₀_eq l
      _ = M l := by rw [← hc, Matrix.mul_assoc, u.hcr, Matrix.mul_one]
  refine ⟨same, ?_⟩
  intro Y _ i p Z grid l
  rw [← same l]
  exact grid l
end Q484.Compression.BoxInputs
