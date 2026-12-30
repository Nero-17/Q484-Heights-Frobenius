import Q484Recovery093StationCoords

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery104StationSupport {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
    (P : Bool → Module.End ℂ box) (correction : Bool → Matrix X X ℂ) :
    letI := u.finΛ
    letI := u.decΛ
    let letter := fun b => Sum.elim (c b) (fun z : Register × Shift => s b z.1 z.2)
    let physical := fun b => correction b +
      ∑ l ∈ terms, weight l • (((word l).map (encode b)).map u.data.1).prod
    let columns := fun A : Matrix X X ℂ =>
      (Finset.univ.filter (fun j => (u.R * A * u.C).col j ≠ 0)).card
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (encode b j) * u.C) →
    (∀ b, LinearMap.toMatrix basis basis (P b) = u.R * correction b * u.C) →
    (physical false - physical true).rank ≤ columns (correction false - correction true) +
      ∑ l ∈ terms, ((word l).map (fun j =>
        columns (u.data.1 (encode false j) - u.data.1 (encode true j)))).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro letter physical columns hletter hcorrection
  have support (A B : Module.End ℂ box) (M N' : Matrix X X ℂ)
      (ha : LinearMap.toMatrix basis basis A = u.R * M * u.C)
      (hb : LinearMap.toMatrix basis basis B = u.R * N' * u.C) :
      Module.finrank ℂ (LinearMap.range (A - B)) ≤ columns (M - N') := by
    have h : LinearMap.toMatrix basis basis (A - B) = u.R * (M - N') * u.C := by
      rw [map_sub, ha, hb, Matrix.mul_sub, Matrix.sub_mul]
    calc
      _ = (LinearMap.toMatrix basis basis (A - B)).rank := by
        rw [Matrix.rank_eq_finrank_range_toLin _ basis basis, Matrix.toLin_toMatrix]
      _ = (u.R * (M - N') * u.C).transpose.rank := by rw [h, Matrix.rank_transpose]
      _ ≤ columns (M - N') := by
        unfold columns
        apply Matrix.rank_le_card_of_support_subset
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  refine (recovery093StationCoords u box basis c s terms weight word encode P correction
    hletter hcorrection).trans (Nat.add_le_add
      (support _ _ _ _ (hcorrection false) (hcorrection true)) ?_)
  apply Finset.sum_le_sum
  intro l _
  induction word l with
  | nil => simp
  | cons j v ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (support _ _ _ _ (hletter false j) (hletter true j)) ih

end Q484.Compression.BoxInputs
