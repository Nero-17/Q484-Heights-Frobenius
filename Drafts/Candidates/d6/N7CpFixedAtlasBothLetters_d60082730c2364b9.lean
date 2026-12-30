import N7CpFixedAtlasBothLevels
import N7CpSameLevelBothLetters
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.Upper Q484.MovingCompare Q484.PositiveSection Q484.Local Q484.Scales Q484.Projection Q484.AddChange NumberField MvPolynomial Matrix Topology in
open scoped CategoryTheory.MonObj NumberField Classical Fin.CommRing in
theorem n7CpFixedAtlasBothLetters :
open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.Upper Q484.MovingCompare Q484.PositiveSection Q484.Local Q484.Scales Q484.Projection Q484.AddChange NumberField MvPolynomial Matrix Topology in
open scoped CategoryTheory.MonObj NumberField Classical Fin.CommRing in
∀ (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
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

    ∀ (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (Z : ℝ) (z : ℕ) (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F),
    d = 2 * Module.finrank K (lieSpace A.variety A.origin) → 0 < d →
    (∀ᶠ j in atTop, letI : NumberField (D j) := towerNumberField K (D j)
      (Module.finrank ℚ (D j) : ℝ) + Q484.Division.rootDiscr (D j) ≤ Z*(m j:ℝ)^z) →
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∀ (cc ee heightSel Cinc : ℕ) (G₀ G : ℝ),
    Fintype.card (Option (Fin d)) * g ≤ cc → 0 ≤ G₀ → 0 ≤ G →
    (∀ᶠ j in atTop, let N := m j ^ k
      ∀ [NeZero N] [NumberField (D j)],
      N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) P →
      Function.Injective (label j) →
      gridSelection (E := E) (receivingRegular E (V i₀) (X i₀) (hx i₀)) (Q j) (label j) place p g
        (⌈smoothR (m j)^31⌉₊^2) cc ee heightSel Cinc G₀ G) →
    ∃ (D₀ dim : ℕ) (cost Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin d → ℂ)),
    0 ≤ cost ∧ 1 ≤ Q₀ ∧ (∀ vec, expC (period (u vec)) = E.ambientKernel ℂ vec) ∧
    ∃ height : ℝ, 0 ≤ height ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ (B₃ T₃ : ℝ) (r₃ : ℕ), 1 ≤ B₃ ∧ 1 ≤ T₃ ∧
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∃ b : ℕ, let w₀ := b*r₃+1
    let d₀ := k+75+b+w₀+b*c+b*a₂+b*a₁
    let R := fun j => smoothR (m j)
    let M₂ := fun j => ⌈precision 0 (m j) (aux j) * R j ^ ((d₀+1:ℕ):ℝ)⌉₊
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ F₀ : ℝ, ∀ len : ℕ, 1 ≤ F₀ → ∀ᶠ j in atTop,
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
      (∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D j →ₐ[K] ℂ_[p],
      ∃ (b : Fin d → ZMod (m j ^ k)) (bad : Finset (FullGrid (Fin d) (m j ^ k))),
        bad.card * (m j ^ k)^2 ≤ (d+1)*(2*C) * Nat.card (FullGrid (Fin d) (m j ^ k)) ∧
        (∀ j₀ : ℕ, Function.Bijective (fun x => x + j₀ • b)) ∧
        (∀ (j₀ : ℕ) x, receivingPoints E σ (j₀ • Q j + label j x) =
          receivingPoints E σ (label j (x + j₀ • b)) + exp (((j₀ : ℂ_[p]) / ((m j ^ k : ℕ) : ℂ_[p])) • (l P))) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep (receivingRegular E (V i) (X i) (hx i)) (Q j) (label j) x, ∀ j₀ a,
          ‖σ (sectionValue (V i) (X i a) (gridBlock (Q j) (label j) x j₀).toMul.left (hx j₀))‖ ≤ H i) ∧
    let currentScale := m j
    let L₀ := F₀ * precision 0 (m j) (aux j)
    let R := R j
    (∀ (i : Fin len) (e : Option (Fin d) → Fin d ↪ Fin len),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      ∀ {F : Type} [Fintype F] (J : ℕ) (_ : J ≤ jetOrder (m j))
        (imagRoot : K) (_ : τ (algebraMap K (D j) imagRoot) = Complex.I)
        (forms : F → Option (Fin d) → (Fin d → ℂ) →ₗ[ℂ] ℂ)
        (m : F → Option (Fin d) → Fin d → ℤ) (a₀ : F → ℤ) (δ : F → ℂ),
        (∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ k, (m w j k : ℂ) * y k) →
        (∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * a₀ w + δ w) →
        (∀ w j k, ‖(m w j k : ℂ)‖ ≤ L₀) → (∀ w, ‖δ w‖ ≤ L₀) →
        let S := jetIndices len J
        ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (idx : Y ≃ FullGrid (Fin d) N × ↥S),
        let b := fun w => stationJetCoeff
          (fun x : FullGrid (Fin d) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ w) (m w) x).val / N))
          (fun _ => fun j => characterDirection (forms w) (δ w) i (fun j => e j) (Pi.single j 1))
        ∃ raw : F → Matrix Y Y (D j),
          (∀ w,
            ∀ σ : (D j) ≃ₐ[K] (D j), ∃ M₀ E₀ : Matrix Y Y ℂ, (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => b w (fullGridPerm (label j) hi ho (Q j) hf σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^((M₂ j)/4)) ∧
    let t' := 62*(g+1)+4
    let W := (currentScale:ℝ)*R^(((d₀+2)+t'+130:ℕ):ℝ)
    ∃ U : Matrix Y Y (D j),
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List F),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => raw i * U) digits W ((2:ℝ)^W))) ∧
    (∀ (i : Fin len) (e : Option (Fin d) → Fin d ↪ Fin len),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      ∀ {F : Type} [Fintype F] (J : ℕ) (_ : J ≤ m j * ⌈R⌉₊^(k+65))
        (imagRoot : K) (_ : τ (algebraMap K (D j) imagRoot) = Complex.I)
        (forms : F → Option (Fin d) → (Fin d → ℂ) →ₗ[ℂ] ℂ)
        (m : F → Option (Fin d) → Fin d → ℤ) (a₀ : F → ℤ) (δ : F → ℂ),
        (∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ k, (m w j k : ℂ) * y k) →
        (∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * a₀ w + δ w) →
        (∀ w j k, ‖(m w j k : ℂ)‖ ≤ L₀) → (∀ w, ‖δ w‖ ≤ L₀) →
        let S := jetIndices len J
        ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (idx : Y ≃ FullGrid (Fin d) N × ↥S),
        let b := fun w => stationJetCoeff
          (fun x : FullGrid (Fin d) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ w) (m w) x).val / N))
          (fun _ => fun j => characterDirection (forms w) (δ w) i (fun j => e j) (Pi.single j 1))
        ∃ raw : F → Matrix Y Y (D j),
          (∀ w, polynomialRow (receivingRegular E (V i₀) (X i₀) (hx i₀)) params good (Q j) (label j) i e idx (M₂ j) D₀ dim Q₀ imagRoot ‖δ w‖ (raw w)) ∧
          (∀ w,
            ∀ σ : (D j) ≃ₐ[K] (D j), ∃ M₀ E₀ : Matrix Y Y ℂ, (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => b w (fullGridPerm (label j) hi ho (Q j) hf σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^((M₂ j)/4)) ∧
    let t' := 62*(g+1)+4
    let W := (currentScale:ℝ)*R^(((d₀+2)+t'+130:ℕ):ℝ)
    ∃ U : Matrix Y Y (D j),
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)) ∧
      letterRates p place W (fun i : Option F => Option.elim i 1 raw * U) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option F)),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W))) := by
  intro p _ K _ _ _ A E I f d k exp Ω _ _ _ _ _ _ V S _ X l P H C m hm D Q label rows r₀ hx i₀ params good model fin period expC hexp onto ker mark aux hscale hk point labels data
  intro place _ _ Z z fw hdim hpos disc t g cc ee heightSel Cinc G₀ G hcg hG₀ hG selection
  have hg : 0 < g := by change d = 2 * g at hdim; omega
  have both := n7CpFixedAtlasBothLevels p E f exp V X l P H C m hm D Q label rows r₀ hx i₀ params good model period expC hexp onto ker mark hscale hk point labels data
  obtain ⟨D₀,dim,cost,Q₀,u,hcost,hQ,hu,height,hh,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB,hT,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,choose⟩ := both
  obtain ⟨b,run⟩ := choose.exists
  refine ⟨D₀,dim,cost,Q₀,u,hcost,hQ,hu,height,hh,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB,hT,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,b,?_⟩
  intro w₀ d₀ R M₂
  obtain ⟨C₂,hC₂,levels⟩ := run 0 ((d₀+1 : ℕ) : ℝ) le_rfl (by positivity)
  refine ⟨C₂,hC₂,?_⟩
  intro F₀ len hF
  have letters := n7CpSameLevelBothLetters (receivingRegular E (V i₀) (X i₀) (hx i₀))
    params good period mark D₀ dim cost Q₀ u height a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂ m aux F₀ len b w₀ d₀
    (w₀*m₀+b+2) k (d₀+2) z p ee heightSel k cc Cinc Z G G₀ hk hcg hdim hh
    (by unfold d₀; omega) le_rfl hG hG₀ hscale (by unfold d₀; omega) hF hC₀ hC₁ hC₂ hcost hQ hb hM
    (by unfold d₀; omega) (by unfold d₀; omega) (by unfold d₀; omega)
    (by unfold d₀; omega) (by unfold d₀; omega)
  filter_upwards [levels,letters,selection,hm,disc] with j hj hl hs hp hd
  intro N eta W r
  obtain ⟨hr,hrOne,hW,hN,hη,hηOne,level⟩ := hj
  refine ⟨hr,hrOne,hW,hN,hη,hηOne,?_⟩
  intro hn
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,div,hi,ho,hf,bound,plain,tube,recv⟩ := level
  have prime : ¬ p ∣ N := fun h => hp.2 ((Fact.out : Nat.Prime p).dvd_of_dvd_pow h)
  exact ⟨bad,hbad,div,hi,ho,hf,bound,plain,tube,recv,
    hl (Ω := Ω) (Q j) (label j) hi ho hf bad plain bound place prime (fw (D j)) hd hg (hs div hi)⟩

end Q484.Main
