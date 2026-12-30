import Q484.TraceFull.RawModel

open Filter
open scoped Matrix.Norms.L2Operator

theorem Q484.TraceFull.n4WidthShapeRawJoin :
open scoped Matrix.Norms.L2Operator in
∀ (widthStep : ∀ (U : ℕ → ℕ) (Node : ℕ → Type) (m s : ℕ → ℕ)
  (A I H : ∀ j, Node j → ℕ)
  (change : ∀ j, ∀ z : Node j, ℕ → Fin 2 →
    Matrix (Fin (A j z) × (Fin (I j z) × Fin (H j z)))
      (Fin (A j z) × (Fin (I j z) × Fin (H j z))) ℂ),
  (∀ᶠ j in Filter.atTop, ∀ z : Node j, 0 < A j z ∧ 0 < I j z ∧ 0 < H j z) →
  (∀ c : ℕ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
    ∀ z : Node j, ∀ k, k < m j * s j → ∀ b,
      ((change j z k b).rank : ℝ) / ((A j z : ℝ) * I j z * H j z) ≤
        ε * ((U j : ℝ)^c)⁻¹) →
  ∀ᶠ j in Filter.atTop, ∀ z : Node j,
    let ρ := ⌊(A j z : ℝ) * I j z * H j z * ((U j : ℝ)^500)⁻¹⌋₊
    (∀ k, k < m j * s j → ∀ b, (change j z k b).rank ≤ ρ) ∧
    (ρ : ℝ) / ((A j z : ℝ) * I j z * H j z) ≤ ((U j : ℝ)^500)⁻¹)
  (rawStep : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop,
∀ (n m N s A I H ρ : ℕ) (err : ℝ),
let X := Fin A × (Fin I × Fin H)
let E := Q484.Spectral.EndIndex (m*s) (Fintype.card (Q484.Smooth.sliceData n m N s))
∀ (blocks : ℕ → Fin 2 → Fin A → Matrix (Fin H) (Fin H) ℂ)
  (change : ℕ → Fin 2 → Matrix X X ℂ)
  (right : Matrix X E ℂ) (left : Matrix E X ℂ)
  (sample model : Matrix (Q484.Smooth.sliceWords m s × Q484.Smooth.sliceEndpoint n m N s) (Q484.Smooth.sliceEndpoint n m N s) ℂ),
  (∀ k, k < m*s → ∀ b a, Real.logb 2 (max 1 ‖blocks k b a‖) ≤ C * (M j : ℝ)^d) →
  (∀ k, k < m*s → ∀ b, (change k b).rank ≤ ρ) →
  (∀ k, k < m*s → ∀ b, Real.logb 2 (max 1 ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (change k b)‖) ≤ C * (M j : ℝ)^d) →
  Real.logb 2 (max 1 ‖right‖) ≤ C * (M j : ℝ)^d →
  Real.logb 2 (max 1 ‖left‖) ≤ C * (M j : ℝ)^d →
  (∀ i l, ‖sample i l - model i l‖ ≤ err) →
  (∀ z : Q484.Criterion.SliceSlot n m N s,
    (left * Q484.Spectral.gaugeProduct (fun k =>
      let letter := Q484.Criterion.chainLetter (Q484.Criterion.sliceWord n m N s z) k
      Q484.Spectral.assignedBlocks (Q484.Spectral.repeatedInput (Fin I) (blocks k letter)) + change k letter) (m*s) * right)
      (Q484.Criterion.sliceOutput n m N s z) (Q484.Criterion.sliceInput n m N s z) = model z.1 z.2) →
  Q484.TraceFull.RawModel (Fin H) (Fin I) n m N s A ρ ((2 : ℝ)^(M j ^ (d+1))) err sample),
∀ (M U : ℕ → ℕ) (Node : ℕ → Type) (n m N s : ℕ → ℕ)
  (A I H : ∀ j, Node j → ℕ) (err : ℕ → ℝ)
  (sample : ∀ j, Node j → Matrix (Q484.Smooth.sliceWords (m j) (s j) × Q484.Smooth.sliceEndpoint (n j) (m j) (N j) (s j)) (Q484.Smooth.sliceEndpoint (n j) (m j) (N j) (s j)) ℂ)
  (change : ∀ j, ∀ z : Node j, ℕ → Fin 2 → Matrix (Fin (A j z) × (Fin (I j z) × Fin (H j z))) (Fin (A j z) × (Fin (I j z) × Fin (H j z))) ℂ)
  (C : ℝ) (d : ℕ),
  Filter.Tendsto M Filter.atTop Filter.atTop →
  (∀ c : ℕ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
    ∀ z : Node j, ∀ k, k < m j * s j → ∀ b,
      ((change j z k b).rank : ℝ) / ((A j z : ℝ) * I j z * H j z) ≤ ε * ((U j : ℝ)^c)⁻¹) →
  (∀ᶠ j in Filter.atTop, ∀ z : Node j,
    0 < A j z ∧ 0 < I j z ∧ 0 < H j z ∧
    Real.logb 2 ((A j z : ℝ)*I j z*H j z) ≤ ((m j*s j:ℕ):ℝ) + Real.logb 2 (Fintype.card (Q484.Smooth.sliceData (n j) (m j) (N j) (s j))) + 1/(U j:ℝ)^201 ∧
    7 + 600 * Real.logb 2 (U j) ≤ ((m j*s j:ℕ):ℝ) - Real.logb 2 (A j z) - 2 * Real.logb 2 (H j z)) →
  (∀ᶠ j in Filter.atTop, ∀ z : Node j,
    let X := Fin (A j z) × (Fin (I j z) × Fin (H j z))
    let E := Q484.Spectral.EndIndex (m j*s j) (Fintype.card (Q484.Smooth.sliceData (n j) (m j) (N j) (s j)))
    ∃ (blocks : ℕ → Fin 2 → Fin (A j z) → Matrix (Fin (H j z)) (Fin (H j z)) ℂ)
      (right : Matrix X E ℂ) (left : Matrix E X ℂ)
      (model : Matrix (Q484.Smooth.sliceWords (m j) (s j) × Q484.Smooth.sliceEndpoint (n j) (m j) (N j) (s j)) (Q484.Smooth.sliceEndpoint (n j) (m j) (N j) (s j)) ℂ),
      (∀ k, k < m j*s j → ∀ b a, Real.logb 2 (max 1 ‖blocks k b a‖) ≤ C * (M j : ℝ)^d) ∧
      (∀ k, k < m j*s j → ∀ b, Real.logb 2 (max 1 ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (change j z k b)‖) ≤ C * (M j : ℝ)^d) ∧
      Real.logb 2 (max 1 ‖right‖) ≤ C * (M j : ℝ)^d ∧
      Real.logb 2 (max 1 ‖left‖) ≤ C * (M j : ℝ)^d ∧
      (∀ i l, ‖sample j z i l - model i l‖ ≤ err j) ∧
      ∀ q : Q484.Criterion.SliceSlot (n j) (m j) (N j) (s j),
        (left * Q484.Spectral.gaugeProduct (fun k =>
          let letter := Q484.Criterion.chainLetter (Q484.Criterion.sliceWord (n j) (m j) (N j) (s j) q) k
          Q484.Spectral.assignedBlocks (Q484.Spectral.repeatedInput (Fin (I j z)) (blocks k letter)) + change j z k letter) (m j*s j) * right)
        (Q484.Criterion.sliceOutput (n j) (m j) (N j) (s j) q) (Q484.Criterion.sliceInput (n j) (m j) (N j) (s j) q) = model q.1 q.2) →
  ∀ᶠ j in Filter.atTop, ∀ z : Node j,
    let ρ := ⌊(A j z : ℝ) * I j z * H j z * ((U j : ℝ)^500)⁻¹⌋₊
    (0 < A j z ∧ 0 < I j z ∧ 0 < H j z ∧
      Real.logb 2 ((A j z : ℝ)*I j z*H j z) ≤ ((m j*s j:ℕ):ℝ) + Real.logb 2 (Fintype.card (Q484.Smooth.sliceData (n j) (m j) (N j) (s j))) + 1/(U j:ℝ)^201 ∧
      7 + 600 * Real.logb 2 (U j) ≤ ((m j*s j:ℕ):ℝ) - Real.logb 2 (A j z) - 2 * Real.logb 2 (H j z) ∧
      (ρ:ℝ) / ((A j z : ℝ)*I j z*H j z) ≤ ((U j:ℝ)^500)⁻¹) ∧
    Q484.TraceFull.RawModel (Fin (H j z)) (Fin (I j z)) (n j) (m j) (N j) (s j) (A j z) ρ ((2:ℝ)^(M j ^ (d+1))) (err j) (sample j z) := by
  intro widthStep rawStep M U Node n m N s A I H err sample change C d hM hsmall hshape hdata
  have hpos : ∀ᶠ j in Filter.atTop, ∀ z : Node j,
      0 < A j z ∧ 0 < I j z ∧ 0 < H j z := by
    filter_upwards [hshape] with j hj
    intro z
    exact ⟨(hj z).1, (hj z).2.1, (hj z).2.2.1⟩
  filter_upwards [widthStep U Node m s A I H change hpos hsmall,
    rawStep M hM C d, hshape, hdata] with j hw hr hs hd
  intro z ρ
  obtain ⟨ha, hi, hh, hvolume, hgap⟩ := hs z
  obtain ⟨blocks, right, left, model, hb, hc, hright, hleft, he, hm⟩ := hd z
  refine ⟨⟨ha, hi, hh, hvolume, hgap, (hw z).2⟩, ?_⟩
  exact hr (n j) (m j) (N j) (s j) (A j z) (I j z) (H j z) ρ (err j)
    blocks (change j z) right left (sample j z) model hb (hw z).1 hc hright hleft he hm
