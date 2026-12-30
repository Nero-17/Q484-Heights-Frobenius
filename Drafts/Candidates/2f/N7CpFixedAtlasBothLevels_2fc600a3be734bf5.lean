import AtlasN7CpBlocks
import Q484.Main.SampledTower
import Q484.Geometry.ReceivingRegular
import Q484.Main.SampledTowerBound
import Q484.Readout.SamplingForget
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.Upper Q484.PositiveSection Q484.Local Q484.Scales Q484.Projection Q484.AddChange NumberField MvPolynomial Matrix Topology
open scoped CategoryTheory.MonObj NumberField Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem n7CpFixedAtlasBothLevels : ∀ (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} (f : A.variety.left ⟶ space I K)
    {d k : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (V : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → E.total.left.Opens)
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type}
    [∀ i, Fintype (S i)]
    (X : ∀ i, S i → Γ(E.total.left,V i))
    (l : E.points →+ (Fin d → ℂ_[p])) (P : E.points)
    (H : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (C : ℕ)
    (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
    (D : ℕ → IntermediateField K Ω) (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (rows : ∀ᶠ r in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin d → ZMod (m r ^ k)),
        bad.card * (m r ^ k)^2 ≤ 2*C * Nat.card (Fin d → ZMod (m r ^ k)) ∧
        ∀ x ∉ bad, rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r x)) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (j • Q r + label r x)))
    (r₀ : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℤ)
    (hx : ∀ i, pointSupport E.total (r₀ i • P).toMul ∈ V i)
    (i₀ : {i : I // Nonempty (f ⁻¹ᵁ U K i)})
    (params : E.parameters (Fin d)) (good : chartGood params)
    (model : sampledModelBound (receivingRegular E (V i₀) (X i₀) (hx i₀)) params good P)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin d → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (expC : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E expC) (onto : Function.Surjective expC)
    (ker : ∀ z : Fin d → ℂ, expC (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {aux : ℕ → ℕ} (hscale : PaperScale m aux) (hk : 0 < k)
    (point : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (D r) Ω E.total (Q r)) =
      expC (((m r ^ k : ℕ) : ℂ)⁻¹ • mark))
    (labels : ∀ᶠ r in atTop, ∀ x, towerPoints K Ω ℂ E.total
      (towerPoints K (D r) Ω E.total (label r x)) =
      periodValue (expC.comp period.toLinearMap.toAddMonoidHom) (m r ^ k) x)
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y),
    let t := baseCoordinates ℂ params good
    ∃ (D₀ dim : ℕ) (cost Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin d → ℂ)),
    0 ≤ cost ∧ 1 ≤ Q₀ ∧ (∀ vec, expC (period (u vec)) = E.ambientKernel ℂ vec) ∧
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
      levelSamplingBound (Ω := Ω) (receivingRegular E (V i₀) (X i₀) (hx i₀)) params good period mark D₀ dim cost Q₀ u height a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
        C₂ (M₂ j) eta W r (Q j) (label j) hi ho hf bad ∧
      levelSampling (Ω := Ω) (receivingRegular E (V i₀) (X i₀) (hx i₀)) params good period mark D₀ dim cost Q₀ u height a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
        C₂ (M₂ j) eta W r (Q j) (label j) hi ho hf bad ∧
      (∀ (g : D j ≃ₐ[K] D j) (x : FullGrid (Fin d) (m j ^ k)) (j₀ : Option (Fin d)) (z : Fin d → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D j) Ω g))
          (gridBlock (Q j) (label j) x j₀) + expC (t.symm z) =
        expC (t.symm (gridLog period t mark (fullGridPerm (label j) hi ho (Q j) hf g x) j₀ + z))) ∧
      ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D j →ₐ[K] ℂ_[p],
      ∃ (b : Fin d → ZMod (m j ^ k)) (bad : Finset (FullGrid (Fin d) (m j ^ k))),
        bad.card * (m j ^ k)^2 ≤ (d+1)*(2*C) * Nat.card (FullGrid (Fin d) (m j ^ k)) ∧
        (∀ j₀ : ℕ, Function.Bijective (fun x => x + j₀ • b)) ∧
        (∀ (j₀ : ℕ) x, receivingPoints E σ (j₀ • Q j + label j x) =
          receivingPoints E σ (label j (x + j₀ • b)) + exp (((j₀ : ℂ_[p]) / ((m j ^ k : ℕ) : ℂ_[p])) • (l P))) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep (receivingRegular E (V i) (X i) (hx i)) (Q j) (label j) x, ∀ j₀ a,
          ‖σ (sectionValue (V i) (X i a) (gridBlock (Q j) (label j) x j₀).toMul.left (hx j₀))‖ ≤ H i := by
  intro p _ K _ _ _ A E I f d k exp Ω _ _ _ _ _ _ V S _ X l P H C m hm D Q label rows r₀ hx i₀ params good model fin period expC hexp onto ker mark aux hscale hk point labels data t
  let chart := fun i => receivingRegular E (V i) (X i) (hx i)
  have one : receivingRows E exp (l P) (V i₀) (X i₀) (H i₀) k m D Q label :=
    ⟨C, rows.mono fun _ hr => hr i₀⟩
  have blocks := atlasN7CpBlocks p E f exp V X l P H C m hm D Q label rows
  have sampled := sampled_towerBound (k := k) (m := m) (D := D) (Q := Q) (label := label)
    E exp (l P) (chart i₀) (H i₀) P params good model period expC hexp onto ker mark hscale hk point labels data one
  unfold towerSamplingBound at sampled
  obtain ⟨_,D₀,dim,cost,Q₀,u,hcost,hQ,hu,height,hh,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB,hT,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,choose⟩ := sampled
  refine ⟨D₀,dim,cost,Q₀,u,hcost,hQ,hu,height,hh,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB,hT,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [choose] with b hbLift
  intro R α β hα hβ M₂
  obtain ⟨C₂,hC₂,run⟩ := hbLift α β hα hβ
  refine ⟨C₂,hC₂,?_⟩
  filter_upwards [run,blocks] with j hj hjBlocks
  obtain ⟨hr,hrOne,hW,hN,hη,hηOne,level⟩ := hj
  refine ⟨hr,hrOne,hW,hN,hη,hηOne,?_⟩
  intro hn
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,div,hi,ho,hf,sampling,tube,_⟩ := level
  refine ⟨bad,hbad,div,hi,ho,hf,sampling,sampling.forget,tube,?_⟩
  intro i σ
  obtain ⟨shift,discard,budget,perm,split,keep⟩ := hjBlocks i σ
  exact ⟨shift,discard,budget,perm,split,fun x h =>
    grid_sections (chart i) σ (Q j) (label j) x (keep x h).1⟩

end Q484.Main
