import AtlasN7CpMarkedInput
import Q484.Main.SampledTowerBound

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter Q484.Projection.ProjectiveChart Q484.Stopping Q484.Scales Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.Upper Q484.PositiveSection Q484.Local
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
theorem atlasN7CpSampledBoundDegree (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} (f : A.variety.left ⟶ space I K)
    {d : ℕ} [Nonempty (Fin d)] (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {base : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → (fieldSource K ⟶ E.total)}
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type} [∀ i, Fintype (S i)]
    (chart : ∀ i, RegularChart E.total (base i) (S i))
    (l : E.points →+ (Fin d → ℂ_[p])) (P : E.points)
    (H : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (C : ℕ)
    (period : (Fin d → ℂ) ≃ₗ[ℂ] (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) (expC : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) →+ fieldRows E.total ℂ)
    (ker : ∀ z : Fin d → ℂ, expC (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    {τ : ℂ} {M : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → ℂ}
    {b size : ℕ} {j q : ℕ → ℕ}
    (allrows : ∀ k : ℕ, ∀ (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
    (D : ℕ → IntermediateField K Ω)
    (hfield : ∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        m r ^ k • Q = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (m r ^ k) Q ∧
        (D r).fixingSubgroup = divStabilizer K Ω (m r ^ k) Q)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y),
    ∀ᶠ r in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin d → ZMod (m r ^ k)),
        bad.card * (m r ^ k)^2 ≤ 2*C * Nat.card (Fin d → ZMod (m r ^ k)) ∧
        ∀ x ∉ bad, rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (label r x)) ∧
          rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (j • Q r + label r x)))
    (params : E.parameters (Fin d)) (good : chartGood params)
    (hexp : complexExponential E expC) (onto : Function.Surjective expC)
    (g : MvPolynomial (Fin d) ℚ) :
    let k := Fintype.card (Fin d) * max 2 g.totalDegree
    ∀ (_ : ∀ᶠ r in atTop, SelectedAt k τ M v p b size r (j r) (q r)),
    let F := fun r => stageSystem k τ M v size (level b size) (cutoff b) r (j r)
    let primes := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (primes r) (q r)
    ∀ (D : ℕ → IntermediateField K Ω)
    (hfield : ∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        m r ^ k • Q = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (m r ^ k) Q ∧
        (D r).fixingSubgroup = divStabilizer K Ω (m r ^ k) Q)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (point : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (D r) Ω E.total (Q r)) =
      expC (((m r ^ k : ℕ) : ℂ)⁻¹ • u))
    (labels : ∀ᶠ r in atTop, ∀ x, towerPoints K Ω ℂ E.total
      (towerPoints K (D r) Ω E.total (label r x)) =
      periodValue (expC.comp period.toLinearMap.toAddMonoidHom) (m r ^ k) x)
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (aux : ℕ → ℕ) (hscale : PaperScale m aux)
    (i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}) (model : sampledModelBound (chart i) params good P),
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
          ‖σ (sectionValue (chart i).U ((chart i).coord a) (gridBlock (Q j) (label j) x j₀).toMul.left (hx j₀))‖ ≤ (H i) := by
  intro k h
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) (le_max_left _ _))
  intro F primes m D hfield Q label point labels data fin aux hscale i model t
  have hp := atlasN7CpMarkedInput p E f exp chart l P H C period expC ker t u h (allrows k)
    D hfield Q label point labels data
  have hmodel := model period expC hexp onto ker u hscale hk
  let D₀ := Classical.choose hmodel
  have stage0 := Classical.choose_spec hmodel
  let dim := Classical.choose stage0
  have stage1 := Classical.choose_spec stage0
  let cost := Classical.choose stage1
  have stage2 := Classical.choose_spec stage1
  let Q₀ := Classical.choose stage2
  have stage3 := Classical.choose_spec stage2
  let kernelMap := Classical.choose stage3
  have stage4 := Classical.choose_spec stage3
  have hP := stage4.1
  have stage5 := stage4.2
  have hQ₀ := stage5.1
  have stage6 := stage5.2
  have hu := stage6.1
  have stage7 := stage6.2
  let height := Classical.choose stage7
  have stage8 := Classical.choose_spec stage7
  have hH := stage8.1
  have stage9 := stage8.2
  let a := Classical.choose stage9
  have stage10 := Classical.choose_spec stage9
  let b₀ := Classical.choose stage10
  have stage11 := Classical.choose_spec stage10
  let m₀ := Classical.choose stage11
  have stage12 := Classical.choose_spec stage11
  let M₁ := Classical.choose stage12
  have stage13 := Classical.choose_spec stage12
  have hb := stage13.1
  have stage14 := stage13.2
  have hM := stage14.1
  have stage15 := stage14.2
  let B₃ := Classical.choose stage15
  have stage16 := Classical.choose_spec stage15
  let T₃ := Classical.choose stage16
  have stage17 := Classical.choose_spec stage16
  let r₃ := Classical.choose stage17
  have stage18 := Classical.choose_spec stage17
  have hB₃ := stage18.1
  have stage19 := stage18.2
  have hT₃ := stage19.1
  have stage20 := stage19.2
  let c := Classical.choose stage20
  have stage21 := Classical.choose_spec stage20
  let a₂ := Classical.choose stage21
  have stage22 := Classical.choose_spec stage21
  let a₁ := Classical.choose stage22
  have stage23 := Classical.choose_spec stage22
  let C₀ := Classical.choose stage23
  have stage24 := Classical.choose_spec stage23
  let C₁ := Classical.choose stage24
  have stage25 := Classical.choose_spec stage24
  have hC₀ := stage25.1
  have stage26 := stage25.2
  have hC₁ := stage26.1
  have stage27 := stage26.2
  have choose := stage27
  refine ⟨D₀,dim,cost,Q₀,kernelMap,hP,hQ₀,hu,height,hH,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  refine choose.mono ?_
  intro b' hb' R α β hα hβ M₂
  have hlevel := hb' α β hα hβ
  have chosen := Classical.choose_spec hlevel
  refine ⟨Classical.choose hlevel, chosen.1, ?_⟩
  refine (((chosen.2.and hp).and point).and labels).mono ?_
  intro r joint
  have hr := joint.1.1.1
  have local₀ := joint.1.1.2
  have hrQ := joint.1.2
  have hrlab := joint.2
  refine ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,?_⟩
  intro hn
  letI : NumberField (D r) := towerNumberField K (D r)
  have allLevels := hr.2.2.2.2.2.2
  have levels := @allLevels hn
  have hbad := Classical.choose_spec levels
  have hd := Classical.choose_spec local₀
  have hhi := Classical.choose_spec hd.2
  have hho := Classical.choose_spec hhi
  have hhf := Classical.choose_spec hho
  exact ⟨Classical.choose levels,hbad.1,hd.1,Classical.choose hd.2,Classical.choose hhi,
    Classical.choose hho,hbad.2 (Ω := Ω) (Q r) (label r) (Classical.choose hd.2)
      (Classical.choose hhi) (Classical.choose hho) hrQ hrlab hd.1,hhf.1,hhf.2 i⟩

#print axioms atlasN7CpSampledBoundDegree
end Q484.Main
