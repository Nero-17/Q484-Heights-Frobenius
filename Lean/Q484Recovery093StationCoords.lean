import Q484Recovery093BoxTransportFull
import Q484Recovery104Station

namespace Q484.Compression.BoxInputs
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem recovery093StationCoords {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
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
    (∀ b j, LinearMap.toMatrix basis basis (letter b j) = u.R * u.data.1 (encode b j) * u.C) →
    (∀ b, LinearMap.toMatrix basis basis (P b) = u.R * correction b * u.C) →
    (physical false - physical true).rank ≤
      Module.finrank ℂ (LinearMap.range (P false - P true)) +
        ∑ l ∈ terms, ((word l).map (fun j => Module.finrank ℂ
          (LinearMap.range (letter false j - letter true j)))).sum := by
  letI := u.finΛ
  letI := u.decΛ
  intro letter physical hletter hcorrection
  let A := fun b => P b + ∑ l ∈ terms,
    weight l • Q484.Tensor.boxWord1712 box (c b) (s b) (word l)
  have h := recovery093BoxTransportFull u box basis (fun _ : Unit => terms)
    (fun b _ l => (word l).map (encode b)) (fun _ _ => weight)
    (fun b _ => correction b) [()] A
  have coord (b : Bool) (v : List (Bool ⊕ (Register × Shift))) :
      LinearMap.toMatrix basis basis (Q484.Tensor.boxWord1712 box (c b) (s b) v) =
        ((v.map (encode b)).map (fun j => u.R * u.data.1 j * u.C)).prod := by
    change LinearMap.toMatrix basis basis (v.map (letter b)).prod = _
    induction v with
    | nil => simp
    | cons j v ih =>
      simp only [List.map_cons, List.prod_cons, LinearMap.toMatrix_mul, hletter b j, ih]
  have hr : (physical false - physical true).rank =
      Module.finrank ℂ (LinearMap.range (A false - A true)) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one] at h
    apply h
    intro b
    simp only [A, map_add, map_sum, map_smul, hcorrection, coord]
  exact hr.trans_le (Q484.Tensor.recovery104Station box (c false) (c true)
    (s false) (s true) terms weight word (P false) (P true))

end Q484.Compression.BoxInputs
