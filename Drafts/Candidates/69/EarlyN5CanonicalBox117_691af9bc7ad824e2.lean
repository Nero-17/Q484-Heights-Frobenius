import EarlyN5FiniteLeg110

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5CanonicalBox117 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E Register Shift : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (code : Bool → (Bool ⊕ (Register × Shift)) → Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    let act := fun A : Matrix X X ℂ => Matrix.toLin basis basis (u.R * A * u.C)
    let c := fun b j => act (u.data.1 (code b (.inl j)))
    let shift := fun b r z => act (u.data.1 (code b (.inr (r,z))))
    let letter := fun b => Sum.elim (c b) (fun t : Register × Shift => shift b t.1 t.2)
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (code b j) * u.C) ∧
    (∀ A B : Matrix X X ℂ, Module.finrank ℂ (LinearMap.range (act A - act B)) = (A - B).rank) := by
  letI := u.finΛ
  letI := u.decΛ
  intro act c shift letter
  constructor
  · intro b j
    cases j with
    | inl j => exact LinearMap.toMatrix_toLin basis basis _
    | inr t => exact LinearMap.toMatrix_toLin basis basis _
  · intro A B
    change Module.finrank ℂ (LinearMap.range
      (Matrix.toLin basis basis (u.R * A * u.C) - Matrix.toLin basis basis (u.R * B * u.C))) = _
    rw [← map_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.rank_eq_finrank_range_toLin _ basis basis]
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · have h : u.C * (u.R * (A - B) * u.C) * u.R = A - B := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u.hcr, Matrix.one_mul,
          Matrix.mul_assoc, u.hcr, Matrix.mul_one]
      calc
        _ = (u.C * (u.R * (A - B) * u.C) * u.R).rank := congrArg Matrix.rank h.symm
        _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Q484.Compression.BoxInputs
