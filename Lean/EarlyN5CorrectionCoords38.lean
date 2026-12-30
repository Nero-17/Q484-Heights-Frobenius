import Q484Recovery093StationCoords

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5CorrectionCoords38 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E I Register Shift L : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (c : Bool → Bool → Module.End ℂ box)
    (s : Bool → Register → Shift → Module.End ℂ box)
    (terms : I → Finset L) (weight : I → L → ℂ)
    (word : I → L → List (Bool ⊕ (Register × Shift)))
    (encode : Bool → (Bool ⊕ (Register × Shift)) → Ξ)
    (correction : Bool → I → Matrix X X ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let P := fun b i => Matrix.toLin basis basis (u.R * correction b i * u.C)
    let letter := fun b => Sum.elim (c b) (fun z : Register × Shift => s b z.1 z.2)
    let physical := fun b i => correction b i +
      ∑ l ∈ terms i, weight i l • (((word i l).map (encode b)).map u.data.1).prod
    (∀ b i, LinearMap.toMatrix basis basis (P b i) = u.R * correction b i * u.C) ∧
    (∀ i, LinearMap.toMatrix basis basis (P false i - P true i) =
      u.R * (correction false i - correction true i) * u.C) ∧
    ((∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (encode b j) * u.C) →
      ∀ i, (physical false i - physical true i).rank ≤
        Module.finrank ℂ (LinearMap.range (P false i - P true i)) +
          ∑ l ∈ terms i, ((word i l).map (fun j => Module.finrank ℂ
            (LinearMap.range (letter false j - letter true j)))).sum) := by
  letI := u.finΛ
  letI := u.decΛ
  intro P letter physical
  have hp (b : Bool) (i : I) :
      LinearMap.toMatrix basis basis (P b i) = u.R * correction b i * u.C := by
    simp [P]
  refine ⟨hp, ?_, ?_⟩
  · intro i
    rw [map_sub, hp, hp, Matrix.mul_sub, Matrix.sub_mul]
  · intro hl i
    exact recovery093StationCoords u box basis c s (terms i) (weight i) (word i) encode
      (fun b => P b i) (fun b => correction b i) hl (fun b => hp b i)

end Q484.Compression.BoxInputs
