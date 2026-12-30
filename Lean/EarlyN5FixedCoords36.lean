import Q484Recovery093StationCoords

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5FixedCoords36 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : Q484.Compression.BoxInputs Ξ X D κ W k m J d₀ N full q)
    {E Register Shift L : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (box : Submodule ℂ E)
    (basis : Module.Basis (((Q484.Compression.RetainedBox full m J × (↥full → u.Λ)) × W) × (Fin k → Fin N)) ℂ box)
    (c : Bool → Bool → Module.End ℂ box)
    (s : Bool → Register → Shift → Module.End ℂ box)
    (terms : Finset L) (weight : L → ℂ)
    (word : L → List (Bool ⊕ (Register × Shift)))
    (encode : Bool → (Bool ⊕ (Register × Shift)) → Ξ)
    (correction : Matrix X X ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let letter := fun b => Sum.elim (c b) (fun z : Register × Shift => s b z.1 z.2)
    let physical := fun b => correction +
      ∑ l ∈ terms, weight l • (((word l).map (encode b)).map u.data.1).prod
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (encode b j) * u.C) →
    (physical false - physical true).rank ≤
      ∑ l ∈ terms, ((word l).map (fun j => Module.finrank ℂ
        (LinearMap.range (letter false j - letter true j)))).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro letter physical hletter
  let P := Matrix.toLin basis basis (u.R * correction * u.C)
  have hP : LinearMap.toMatrix basis basis P = u.R * correction * u.C := by
    simp [P]
  have h := recovery093StationCoords u box basis c s terms weight word encode
    (fun _ => P) (fun _ => correction) hletter (fun _ => hP)
  have hz : Module.finrank ℂ (LinearMap.range (P - P)) = 0 := by
    rw [sub_self, LinearMap.range_zero, finrank_bot]
  exact h.trans (by rw [hz, Nat.zero_add])

end Q484.Compression.BoxInputs
