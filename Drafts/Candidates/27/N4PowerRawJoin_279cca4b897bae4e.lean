import Q484.TraceFull.RawModel

open Filter Q484.Spectral Q484.Criterion
open scoped Matrix.Norms.L2Operator

theorem Q484.TraceFull.n4PowerRawJoin :
open Filter in
open scoped Matrix.Norms.L2Operator in
∀ (absorb : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop, ∀ x : ℝ,
    Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2 : ℝ)^(M j ^ (d+1))
)
(entry : open scoped Matrix.Norms.L2Operator in
∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (budget : ℝ), ‖A‖ ≤ budget → ∀ i j, ‖A i j‖ ≤ budget
)
(blockBound : open scoped Matrix.Norms.L2Operator in
∀ (absorb : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop, ∀ x : ℝ,
    Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2 : ℝ)^(M j ^ (d+1)))
  (entry : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (budget : ℝ), ‖A‖ ≤ budget → ∀ i j, ‖A i j‖ ≤ budget)
  (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop,
  ∀ (stations copies core : ℕ)
    (blocks : ℕ → Fin 2 → Fin copies → Matrix (Fin core) (Fin core) ℂ),
    (∀ k, k < stations → ∀ b a,
      Real.logb 2 (max 1 ‖blocks k b a‖) ≤ C * (M j : ℝ)^d) →
    ∃ extended : ℕ → Fin 2 → Fin copies → Matrix (Fin core) (Fin core) ℂ,
      (∀ k, k < stations → extended k = blocks k) ∧
      (∀ k, stations ≤ k → ∀ b a, extended k b a = 0) ∧
      ∀ k b a r l, ‖extended k b a r l‖ ≤ (2 : ℝ)^(M j ^ (d+1))
)
(changeBound : open Filter in
∀ (absorb : ∀ M : ℕ → ℕ, Tendsto M atTop atTop → ∀ C : ℝ, ∀ d : ℕ,
  ∀ᶠ j in atTop, ∀ x : ℝ, Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2:ℝ)^(M j^(d+1))),
∀ M : ℕ → ℕ, Tendsto M atTop atTop → ∀ C : ℝ, ∀ d : ℕ,
∀ᶠ j in atTop, ∀ (X : Type) [Fintype X] [DecidableEq X] (s ρ : ℕ)
  (change : ℕ → Fin 2 → Matrix X X ℂ),
  (∀ i < s, ∀ b, (change i b).rank ≤ ρ) →
  (∀ i < s, ∀ b, Real.logb 2 (max 1 ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (change i b)‖) ≤ C * (M j : ℝ)^d) →
  ∃ padded : ℕ → Fin 2 → Matrix X X ℂ,
    (∀ i < s, ∀ b, padded i b = change i b) ∧
    (∀ i, s ≤ i → ∀ b, padded i b = 0) ∧
    (∀ i b, (padded i b).rank ≤ ρ) ∧
    (∀ i b x y, ‖padded i b x y‖ ≤ (2:ℝ)^(M j^(d+1))) ∧
    ∀ (blocks : ℕ → Matrix X X ℂ) (letter : ℕ → Fin 2),
      Q484.Spectral.gaugeProduct (fun i => blocks i + padded i (letter i)) s =
      Q484.Spectral.gaugeProduct (fun i => blocks i + change i (letter i)) s
)
(leftBound : open scoped Matrix.Norms.L2Operator in
∀ (absorb : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop, ∀ x : ℝ,
    Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2 : ℝ)^(M j ^ (d+1)))
  (entry : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (budget : ℝ), ‖A‖ ≤ budget → ∀ i j, ‖A i j‖ ≤ budget)
  (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop,
    ∀ (stations dim copies rep core : ℕ)
      (left : Matrix ((Fin stations → Fin 2) × Fin dim) (Fin copies × (Fin rep × Fin core)) ℂ),
      Real.logb 2 (max 1 ‖left‖) ≤ C * (M j : ℝ)^d →
      ∀ i l, ‖left i l‖ ≤ (2 : ℝ)^(M j ^ (d+1))
)
(rightBound : open scoped Matrix.Norms.L2Operator in
∀ (absorb : ∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop, ∀ x : ℝ,
    Real.logb 2 (max 1 x) ≤ C * (M j : ℝ)^d → x ≤ (2 : ℝ)^(M j ^ (d+1)))
  (entry : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (budget : ℝ), ‖A‖ ≤ budget → ∀ i j, ‖A i j‖ ≤ budget)
  (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
  ∀ (C : ℝ) (d : ℕ), ∀ᶠ j in Filter.atTop,
  ∀ (copies rep core steps dim : ℕ)
    (right : Matrix (Fin copies × (Fin rep × Fin core)) ((Fin steps → Fin 2) × Fin dim) ℂ),
    Real.logb 2 (max 1 ‖right‖) ≤ C * (M j : ℝ)^d →
    ∀ i l, ‖right i l‖ ≤ (2 : ℝ)^(M j ^ (d+1))
)
(agreePrefix : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A B : ℕ → Matrix ι ι ℂ) (stations : ℕ), (∀ k, k < stations → A k = B k) → Q484.Spectral.gaugeProduct A stations = Q484.Spectral.gaugeProduct B stations
),
∀ (M : ℕ → ℕ), Filter.Tendsto M Filter.atTop Filter.atTop →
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
  Q484.TraceFull.RawModel (Fin H) (Fin I) n m N s A ρ ((2 : ℝ)^(M j ^ (d+1))) err sample := by
  intro absorb entry blockBound changeBound leftBound rightBound agreePrefix M hM C d
  filter_upwards [blockBound absorb entry M hM C d, changeBound absorb M hM C d,
    leftBound absorb entry M hM C d, rightBound absorb entry M hM C d] with j hb hc hl hr
  intro n m N s A I H ρ err X E blocks change right left sample model
    hblocks hrank hchange hright hleft herror hmodel
  obtain ⟨extended, heq, _, hentries⟩ := hb (m*s) A H blocks hblocks
  obtain ⟨padded, hpad, _, hwidth, hcost, _⟩ := hc X (m*s) ρ change hrank hchange
  refine ⟨extended, padded, right, left, model, hentries, hwidth, hcost,
    hr A I H (m*s) (Fintype.card (Q484.Smooth.sliceData n m N s)) right hright,
    hl (m*s) (Fintype.card (Q484.Smooth.sliceData n m N s)) A I H left hleft,
    herror, ?_⟩
  intro z
  have hp := agreePrefix
    (fun k =>
      let b := chainLetter (sliceWord n m N s z) k
      assignedBlocks (repeatedInput (Fin I) (extended k b)) + padded k b)
    (fun k =>
      let b := chainLetter (sliceWord n m N s z) k
      assignedBlocks (repeatedInput (Fin I) (blocks k b)) + change k b)
    (m*s) (by
      intro k hk
      simp only [heq k hk, hpad k hk])
  rw [hp]
  exact hmodel z
