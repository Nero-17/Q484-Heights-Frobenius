import Q484.Readout.SamplingForget
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Readout Q484.Main Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.Scales Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
open scoped CategoryTheory.MonObj NumberField Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
theorem n7CpSampledModelForget :
∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ} {ρ : Type} [Fintype ρ]
    {x₀ : fieldSource K ⟶ E.total} (C : RegularChart E.total x₀ ρ)
    (params : E.parameters (Fin n)) (good : chartGood params) (R₀ : E.points),
    sampledModelBound C params good R₀ →
    sampledModel C params good R₀ ∧
    (∀ (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
      (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
    complexExponential E exp → Function.Surjective exp →
    (∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
    ∀ (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
      {scale aux : ℕ → ℕ}, PaperScale scale aux → ∀ {k : ℕ}, 0 < k →
    ∃ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    0 ≤ P ∧ 1 ≤ Q₀ ∧ (∀ v, exp (period (u v)) = E.ambientKernel ℂ v) ∧
    ∃ H : ℝ, 0 ≤ H ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ (B₃ T₃ : ℝ) (r₃ : ℕ), 1 ≤ B₃ ∧ 1 ≤ T₃ ∧
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    let R := fun j => smoothR (scale j)
    ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
    let M₂ := fun j => ⌈precision α (scale j) (aux j) * R j ^ β⌉₊
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in atTop,
    let N := scale j ^ k
    let eta := (R j ^ b)⁻¹
    let W := R j ^ (b*r₃+1)
    let r := 1 / R j ^ ((b*r₃+1)*m₀+b+2)
    0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ 0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R j⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    ∀ {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω]
      [Algebra L Ω] [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (_ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • mark))
      (_ : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
        periodValue (exp.comp period.toLinearMap.toAddMonoidHom) N v)
      (_ : N • Q = restrictPoints E.total (fieldPointArrow K L) R₀),
      levelSamplingBound (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
        C₂ (M₂ j) eta W r Q label hi ho hf bad ∧
      levelSampling (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
        C₂ (M₂ j) eta W r Q label hi ho hf bad) := by
  intro K _ _ _ A E n ρ _ x₀ C params good R₀ model
  constructor
  all_goals
    intro period exp hexp onto ker mark scale aux hscale k hk
    obtain ⟨D₀,d,P₀,Q₀,u,hP₀,hQ₀,hu,H,hH,A₀,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
      c₀,a₂,a₁,C₀,C₁,hC₀,hC₁,choose⟩ := model period exp hexp onto ker mark hscale hk
    refine ⟨D₀,d,P₀,Q₀,u,hP₀,hQ₀,hu,H,hH,A₀,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
      c₀,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
    filter_upwards [choose] with b' hb'
    intro R α β hα hβ M₂
    obtain ⟨C₂,hC₂,run⟩ := hb' α β hα hβ
    refine ⟨C₂,hC₂,?_⟩
    filter_upwards [run] with j hj
    obtain ⟨hr,hr',hW',hN,hη,hη',levels⟩ := hj
    refine ⟨hr,hr',hW',hN,hη,hη',?_⟩
    intro hn'
    obtain ⟨bad,hbad,level⟩ := levels
    refine ⟨bad,hbad,?_⟩
    intro F Ω' _ _ _ _ _ _ _ _ _ Q labels inj sur fixed point vals eq
    have original := @level F Ω' _ _ _ _ _ _ _ _ _ Q labels inj sur fixed point vals eq
    have projected := @levelSamplingBound.forget K F Ω' _ _ _ _ _ _ _ _ _ _ _ _ A E n (scale j ^ k) hn' ρ _ x₀ C params good period mark D₀ d P₀ Q₀ u H A₀ b₀ m₀ M₁ c₀ a₂ a₁ C₀ C₁ C₂ (M₂ j) _ _ _ Q labels inj sur fixed bad (@original)
    first | exact @projected | exact And.intro (@original) (@projected)
end Q484.Main
