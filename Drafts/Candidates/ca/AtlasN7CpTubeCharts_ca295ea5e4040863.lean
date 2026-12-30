import Q484.Main.SampledTubeChart

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter Q484.Projection.ProjectiveChart Q484.Stopping Q484.Scales Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.Upper Q484.PositiveSection Q484.Local
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
theorem atlasN7CpTubeCharts (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K)
    {d : ℕ} [Nonempty (Fin d)] (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {base : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → (fieldSource K ⟶ E.total)}
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type} [∀ i, Fintype (S i)]
    (chart : ∀ i, RegularChart E.total (base i) (S i))
    (l : E.points →+ (Fin d → ℂ_[p])) (P : E.points)
    (H : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (C : ℕ)
    (period : (Fin d → ℂ) ≃ₗ[ℂ] (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) (expC : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) →+ fieldRows E.total ℂ)
    (u : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (params : E.parameters (Fin d)) (good : chartGood params)
    {k : ℕ} {m : ℕ → ℕ} (D : ℕ → IntermediateField K Ω)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    [fin : ∀ r, FiniteDimensional K (D r)]
    (aux : ℕ → ℕ) (hscale : PaperScale m aux) (hk : 0 < k) [IsAlgClosed ℂ_[p]] :
    let expanded := fun i : {i : I // Nonempty (f ⁻¹ᵁ U K i)} =>
    let t := baseCoordinates ℂ params good
    ∃ (D₀ dim : ℕ) (cost Q₀ : ℝ) (kernelMap : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin d → ℂ)),
    0 ≤ cost ∧ 1 ≤ Q₀ ∧ (∀ vec, expC (period (kernelMap vec)) = E.ambientKernel ℂ vec) ∧
    ∃ height : ℝ, 0 ≤ height ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ (B₃ T₃ : ℝ) (r₃ : ℕ), 1 ≤ B₃ ∧ 1 ≤ T₃ ∧
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    let R := fun j => smoothR (m j)
    ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
    let M₂ := fun j => ⌈precision α (m j) (aux j) * R j ^ β⌉₊
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in atTop,
    let N := m j ^ k
    let eta := (R j ^ b)⁻¹
    let W := R j ^ (b*r₃+1)
    let r := 1 / R j ^ ((b*r₃+1)*m₀+b+2)
    0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ 0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
    ∃ bad : Finset (FullGrid (Fin d) N),
    bad.card * ⌊R j⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin d) N) ∧
    letI : NumberField (D j) := towerNumberField K (D j)
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) P ∧
    ∃ (hi : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hf : ∀ g : D j ≃ₐ[K] D j, g • (N • Q j) = N • Q j),
      levelSamplingBound (Ω := Ω) (chart i) params good period u D₀ dim cost Q₀ kernelMap height a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
        C₂ (M₂ j) eta W r (Q j) (label j) hi ho hf bad ∧
      (∀ (g : D j ≃ₐ[K] D j) (x : FullGrid (Fin d) (m j ^ k)) (j₀ : Option (Fin d)) (z : Fin d → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D j) Ω g))
          (gridBlock (Q j) (label j) x j₀) + expC (t.symm z) =
        expC (t.symm (gridLog period t u (fullGridPerm (label j) hi ho (Q j) hf g x) j₀ + z))) ∧
      ∀ σ : D j →ₐ[K] ℂ_[p],
      ∃ (b : Fin d → ZMod (m j ^ k)) (bad : Finset (FullGrid (Fin d) (m j ^ k))),
        bad.card * (m j ^ k)^2 ≤ (d+1)*(2*C) * Nat.card (FullGrid (Fin d) (m j ^ k)) ∧
        (∀ j₀ : ℕ, Function.Bijective (fun x => x + j₀ • b)) ∧
        (∀ (j₀ : ℕ) x, receivingPoints E σ (j₀ • Q j + label j x) =
          receivingPoints E σ (label j (x + j₀ • b)) + exp (((j₀ : ℂ_[p]) / ((m j ^ k : ℕ) : ℂ_[p])) • (l P))) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep (chart i) (Q j) (label j) x, ∀ j₀ a,
          ‖σ (sectionValue (chart i).U ((chart i).coord a) (gridBlock (Q j) (label j) x j₀).toMul.left (hx j₀))‖ ≤ (H i)
    (∀ i, expanded i → towerSamplingBound (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E exp (l P) (chart i) (H i) P params good period expC u aux) →
    (∀ i, expanded i) →
    let t := baseCoordinates ℂ params good
    ∀ᶠ j in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)},
    let N := m j ^ k
    ∀ [NeZero N],
    ∃ badChart : Finset (FullGrid (Fin d) N),
      badChart.card * ⌊smoothR (m j)⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin d) N) ∧
      (∀ x ∉ badChart, chartKeep (chart i) (Q j) (label j) x) ∧
    ∀ (hi : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hf : ∀ g : D j ≃ₐ[K] D j, g • (N • Q j) = N • Q j),
      (∀ (g : D j ≃ₐ[K] D j) (x : FullGrid (Fin d) (m j ^ k)) (j₀ : Option (Fin d)) (z : Fin d → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D j) Ω g))
          (gridBlock (Q j) (label j) x j₀) + expC (t.symm z) =
        expC (t.symm (gridLog period t u (fullGridPerm (label j) hi ho (Q j) hf g x) j₀ + z))) := by
  classical
  intro expanded pack inputs t
  apply Filter.eventually_all.mpr
  intro i
  exact sampled_tube_chart E exp (l P) (chart i) (H i) P params good period expC u aux hscale hk
    (pack i (inputs i))

#print axioms atlasN7CpTubeCharts
end Q484.Main
