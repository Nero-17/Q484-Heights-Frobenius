import Q484.Compression.AssembleBox

namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5InnerLetter42 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E Register Shift : Type} [AddCommGroup E] [Module ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (c : Bool → Bool → Module.End ℂ box)
    (shift : Bool → Register → Shift → Module.End ℂ box)
    (code : Bool → (Bool ⊕ (Register × Shift)) → Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    let v := fun w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full u.B₀)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun j => (u.e (t j)).1)) t
    let inner := fun l => boxAlphabet N (fun s i => spectatorAction W (labelAction full m J)
      (fun w => ∑ a, (u.x l s i w a : ℂ) • v w a)) (u.letter l)
    let letter := fun b => Sum.elim (c b) (fun t : Register × Shift => shift b t.1 t.2)
    (∀ l, u.R * u.data.1 l * u.C = inner l) ∧
    ((∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (code b j) * u.C) ↔
      (∀ b sign, LinearMap.toMatrix basis basis (c b sign) = inner (code b (.inl sign))) ∧
      (∀ b r a, LinearMap.toMatrix basis basis (shift b r a) = inner (code b (.inr (r,a))))) := by
  letI := u.finΛ
  letI := u.decΛ
  intro v inner letter
  have coord (l : Ξ) : u.R * u.data.1 l * u.C = inner l := by
    have h : u.data.1 l = u.C * inner l * u.R := u.U₀_eq l
    rw [h, ← Matrix.mul_assoc u.R, ← Matrix.mul_assoc u.R, u.hrc,
      Matrix.one_mul, Matrix.mul_assoc, u.hrc, Matrix.mul_one]
  refine ⟨coord, ?_⟩
  constructor
  · intro h
    constructor
    · intro b sign
      exact (h b (.inl sign)).trans (coord _)
    · intro b r a
      exact (h b (.inr (r,a))).trans (coord _)
  · rintro ⟨hc, hs⟩ b j
    rw [coord]
    rcases j with sign | ⟨r,a⟩
    · exact hc b sign
    · exact hs b r a

end Q484.Compression.BoxInputs
