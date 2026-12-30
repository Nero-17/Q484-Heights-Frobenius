import Q484.Compression.AssembleBox

namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskColumns50 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E I : Type} [AddCommGroup E] [Module ℂ E] (box : Submodule ℂ E)
    (basis : Module.Basis (((RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (axis : I ≃ (((RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)))
    (l : Ξ) (mask : Finset (Fin k)) (hl : u.letter l = .inr mask)
    (scalar : W → κ → ℂ)
    (hs : ∀ w a (t : ↥full → u.Λ), u.scalar w a (fun j => (u.e (t j)).1) = scalar w a)
    (couple : Module.End ℂ box) :
    letI := u.finΛ
    letI := u.decΛ
    let v := fun w a => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (scalar w a)
    let blocks := Matrix.blockDiagonal (fun i : Fin k → Fin N =>
      spectatorAction W (labelAction full m J)
        (fun w => ∑ a, (u.x l mask i w a : ℂ) • v w a))
    (∀ x y : I, basis.repr (couple (basis (axis y))) (axis x) =
      blocks (axis x) (axis y)) ↔
      LinearMap.toMatrix basis basis couple = u.R * u.data.1 l * u.C := by
  letI := u.finΛ
  letI := u.decΛ
  intro v blocks
  have h : u.data.1 l = u.C * blocks * u.R := by
    have hu := u.U₀_eq l
    dsimp only at hu
    rw [hl] at hu
    simp only [hs] at hu
    exact hu
  rw [h, ← Matrix.mul_assoc u.R, ← Matrix.mul_assoc u.R, u.hrc,
    Matrix.one_mul, Matrix.mul_assoc, u.hrc, Matrix.mul_one]
  constructor
  · intro hcol
    ext x y
    obtain ⟨i,rfl⟩ := axis.surjective x
    obtain ⟨j,rfl⟩ := axis.surjective y
    simpa only [LinearMap.toMatrix_apply] using hcol i j
  · intro he x y
    simpa only [LinearMap.toMatrix_apply] using
      congrArg (fun M => M (axis x) (axis y)) he

end Q484.Compression.BoxInputs
