import Q484.Main.TowerLetters

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter Q484.Projection.ProjectiveChart Q484.Spread Q484.Upper
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option maxHeartbeats 4200000
theorem atlasN7CpTowerLetters (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} (f : A.variety.left ⟶ space I K)
    {d k : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {base : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → (fieldSource K ⟶ E.total)}
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type} [∀ i, Fintype (S i)]
    (chart : ∀ i, RegularChart E.total (base i) (S i))
    {T : Type} [AddCommGroup T] [Module ℂ T]
    (l : E.points →+ (Fin d → ℂ_[p])) (P : E.points)
    (H : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (C : ℕ)
    (m : ℕ → ℕ)
    (D : ℕ → IntermediateField K Ω) (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (period : (Fin d → ℂ) ≃ₗ[ℂ] T) (expC : T →+ fieldRows E.total ℂ)
    (t : T ≃ₗ[ℂ] (Fin d → ℂ)) (u : T)
    (params : E.parameters (Fin d)) (good : chartGood params)
    (control : ∀ i, characterControl (chart i) params good P)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (input : ∀ᶠ r in atTop, ∃ hn : NeZero (m r ^ k),
      letI : NeZero (m r ^ k) := hn
      m r ^ k • Q r = restrictPoints E.total (fieldPointArrow K (D r)) P ∧
      ∃ (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
        (hf : ∀ g : D r ≃ₐ[K] D r, g • (m r ^ k • Q r) = m r ^ k • Q r),
      (∀ (g : D r ≃ₐ[K] D r) (x : FullGrid (Fin d) (m r ^ k)) (j : Option (Fin d)) (z : Fin d → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D r) Ω g))
          (gridBlock (Q r) (label r) x j) + expC (t.symm z) =
        expC (t.symm (gridLog period t u (fullGridPerm (label r) hi ho (Q r) hf g x) j + z))) ∧
      ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
      ∃ (b : Fin d → ZMod (m r ^ k)) (bad : Finset (FullGrid (Fin d) (m r ^ k))),
        bad.card * (m r ^ k)^2 ≤ (d+1)*(2*C) * Nat.card (FullGrid (Fin d) (m r ^ k)) ∧
        (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
        (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
          receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep (chart i) (Q r) (label r) x, ∀ j a,
          ‖σ (sectionValue (chart i).U ((chart i).coord a) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤ H i) :
    ∃ (height : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (a b₀ m₀ : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℕ)
      (M₁ : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ),
      (∀ i, 0 ≤ height i ∧ 0 < b₀ i ∧ 1 ≤ M₁ i) ∧
    ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)],
      letI : NumberField (D r) := towerNumberField K (D r)
      m r ^ k • Q r = restrictPoints E.total (fieldPointArrow K (D r)) P ∧
      ∃ (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
        (hf : ∀ g : D r ≃ₐ[K] D r, g • (m r ^ k • Q r) = m r ^ k • Q r),
      (∀ i, levelCharacters (chart i) params good (height i) (a i) (b₀ i) (m₀ i) (M₁ i)
          (Q r) (label r) hi ho hf) ∧
      (∀ (g : D r ≃ₐ[K] D r) (x : FullGrid (Fin d) (m r ^ k)) (j : Option (Fin d)) (z : Fin d → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D r) Ω g))
          (gridBlock (Q r) (label r) x j) + expC (t.symm z) =
        expC (t.symm (gridLog period t u (fullGridPerm (label r) hi ho (Q r) hf g x) j + z))) ∧
      ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
      ∃ (b : Fin d → ZMod (m r ^ k)) (bad : Finset (FullGrid (Fin d) (m r ^ k))),
        bad.card * (m r ^ k)^2 ≤ (d+1)*(2*C) * Nat.card (FullGrid (Fin d) (m r ^ k)) ∧
        (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
        (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
          receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep (chart i) (Q r) (label r) x, ∀ j a,
          ‖σ (sectionValue (chart i).U ((chart i).coord a) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤ H i := by
  classical
  have perChart : ∀ i, ∃ (height : ℝ) (a b₀ m₀ : ℕ) (M₁ : ℝ),
      (0 ≤ height ∧ 0 < b₀ ∧ 1 ≤ M₁) ∧
      ∀ r, ∀ [NeZero (m r ^ k)],
      letI : NumberField (D r) := towerNumberField K (D r)
      ∀ (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
        (hf : ∀ g : D r ≃ₐ[K] D r, g • (m r ^ k • Q r) = m r ^ k • Q r),
      m r ^ k • Q r = restrictPoints E.total (fieldPointArrow K (D r)) P →
      levelCharacters (chart i) params good height a b₀ m₀ M₁ (Q r) (label r) hi ho hf := by
    intro i
    obtain ⟨height,hH,a,b₀,m₀,M₁,hb,hM,letters⟩ := control i
    refine ⟨height,a,b₀,m₀,M₁,⟨hH,hb,hM⟩,?_⟩
    intro r hn
    letI : NumberField (D r) := towerNumberField K (D r)
    intro hi ho hf div dim j emb radius pos small
    exact letters (Q r) (label r) hi ho hf j emb radius pos small div
  choose height a b₀ m₀ M₁ valid letters using perChart
  refine ⟨height,a,b₀,m₀,M₁,valid,?_⟩
  filter_upwards [input] with r hr
  intro hn
  letI : NumberField (D r) := towerNumberField K (D r)
  obtain ⟨_,div,hi,ho,hf,tube,recv⟩ := hr
  exact ⟨div,hi,ho,hf,fun i => letters i r hi ho hf div,tube,recv⟩

#print axioms atlasN7CpTowerLetters
end Q484.Main
