import AtlasN7CpMarkedInput
import Q484.Main.SampledTower

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter Q484.Projection.ProjectiveChart Q484.Stopping Q484.Scales Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.Upper Q484.PositiveSection Q484.Local
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
theorem atlasN7CpSampled (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} (f : A.variety.left ⟶ space I K)
    {d k : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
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
    (h : ∀ᶠ r in atTop, SelectedAt k τ M v p b size r (j r) (q r))
    (allrows : ∀ (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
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
    (hk : 0 < k) :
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
    (i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}) (model : sampledModel (chart i) params good P),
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
      levelSampling (Ω := Ω) (chart i) params good period u D₀ dim cost Q₀ kernelMap height a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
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
  intro F primes m D hfield Q label point labels data fin aux hscale i model t
  have hp := atlasN7CpMarkedInput p E f exp chart l P H C period expC ker t u h allrows
    D hfield Q label point labels data
  have fixedSampling :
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
      let eta := (R j ^ b)⁻¹
      let W := R j ^ (b*r₃+1)
      let r := 1 / R j ^ ((b*r₃+1)*m₀+b+2)
      0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ 0 < (m j ^ k) ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero (m j ^ k)],
      ∃ bad : Finset (FullGrid (Fin d) (m j ^ k)),
      bad.card * ⌊R j⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin d) (m j ^ k)) ∧
      letI : NumberField (D j) := towerNumberField K (D j)
      (m j ^ k) • Q j = restrictPoints E.total (fieldPointArrow K (D j)) P ∧
      ∃ (hi : Function.Injective (label j))
        (ho : ∀ y : fieldRows E.total (D j), (m j ^ k) • y = 0 → ∃ x, label j x = y)
        (hf : ∀ g : D j ≃ₐ[K] D j, g • ((m j ^ k) • Q j) = (m j ^ k) • Q j),
        levelSampling (Ω := Ω) (chart i) params good period u D₀ dim cost Q₀ kernelMap height a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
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
    have modelData := model period expC hexp onto ker u hscale hk
    let D₀ := Exists.choose modelData
    have restD₀ := Exists.choose_spec modelData
    let dim := Exists.choose restD₀
    have restdim := Exists.choose_spec restD₀
    let cost := Exists.choose restdim
    have restcost := Exists.choose_spec restdim
    let Q₀ := Exists.choose restcost
    have restQ₀ := Exists.choose_spec restcost
    let kernelMap := Exists.choose restQ₀
    have restkernelMap := Exists.choose_spec restQ₀
    have hP := restkernelMap.1
    have hQ₀ := restkernelMap.2.1
    have hu := restkernelMap.2.2.1
    let height := Exists.choose restkernelMap.2.2.2
    have restheight := Exists.choose_spec restkernelMap.2.2.2
    have hH := restheight.1
    let a := Exists.choose restheight.2
    have resta := Exists.choose_spec restheight.2
    let b₀ := Exists.choose resta
    have restb₀ := Exists.choose_spec resta
    let m₀ := Exists.choose restb₀
    have restm₀ := Exists.choose_spec restb₀
    let M₁ := Exists.choose restm₀
    have restM₁ := Exists.choose_spec restm₀
    have hb := restM₁.1
    have hM := restM₁.2.1
    let B₃ := Exists.choose restM₁.2.2
    have restB₃ := Exists.choose_spec restM₁.2.2
    let T₃ := Exists.choose restB₃
    have restT₃ := Exists.choose_spec restB₃
    let r₃ := Exists.choose restT₃
    have restr₃ := Exists.choose_spec restT₃
    have hB₃ := restr₃.1
    have hT₃ := restr₃.2.1
    let c := Exists.choose restr₃.2.2
    have restc := Exists.choose_spec restr₃.2.2
    let a₂ := Exists.choose restc
    have resta₂ := Exists.choose_spec restc
    let a₁ := Exists.choose resta₂
    have resta₁ := Exists.choose_spec resta₂
    let C₀ := Exists.choose resta₁
    have restC₀ := Exists.choose_spec resta₁
    let C₁ := Exists.choose restC₀
    have restC₁ := Exists.choose_spec restC₀
    have hC₀ := restC₁.1
    have hC₁ := restC₁.2.1
    have choose := restC₁.2.2
    refine ⟨D₀,dim,cost,Q₀,kernelMap,hP,hQ₀,hu,height,hH,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
      c,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
    filter_upwards [choose] with b' hb'
    intro R α β hα hβ M₂
    let C₂ := Exists.choose (hb' α β hα hβ)
    have control := Exists.choose_spec (hb' α β hα hβ)
    have hC₂ := control.1
    have run := control.2
    refine ⟨C₂,hC₂,?_⟩
    filter_upwards [run,hp,point,labels] with r hr local₀ hrQ hrlab
    obtain ⟨hr₀,hr',hW,hN,hη,hη',levels⟩ := hr
    refine ⟨hr₀,hr',hW,hN,hη,hη',?_⟩
    intro hn
    letI : NumberField (D r) := towerNumberField K (D r)
    obtain ⟨bad,hbad,level⟩ := levels
    obtain ⟨_,div,hi,ho,hf,tube,recv⟩ := local₀
    exact ⟨bad,hbad,div,hi,ho,hf,level (Ω := Ω) (Q r) (label r) hi ho hf hrQ hrlab div,tube,recv i⟩
  exact fixedSampling

#print axioms atlasN7CpSampled
end Q484.Main
