import AtlasN7CpMarkedInput
import Q484.FourierCut.ChartKeepScale
import Q484.Scales.Paper
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter Q484.Projection.ProjectiveChart Q484.Stopping Q484.Scales
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
theorem n7CpMarkedSameChartScale :
∀ (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} (f : A.variety.left ⟶ space I K)
    {d k : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    {Ω : Type} [Field Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {base : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → (fieldSource K ⟶ E.total)}
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type} [∀ i, Fintype (S i)]
    (chart : ∀ i, RegularChart E.total (base i) (S i))
    {T : Type} [AddCommGroup T] [Module ℂ T]
    (l : E.points →+ (Fin d → ℂ_[p])) (P : E.points)
    (H : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (C : ℕ)
    (period : (Fin d → ℂ) ≃ₗ[ℂ] T) (expC : T →+ fieldRows E.total ℂ)
    (ker : ∀ z : Fin d → ℂ, expC (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : T ≃ₗ[ℂ] (Fin d → ℂ)) (u : T)
    {τ : ℂ} {M : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → ℂ}
    {b size : ℕ} {j q : ℕ → ℕ}
    (hk : 0 < k) (hb : 0 < b)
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
          rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (j • Q r + label r x))),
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
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y),
    ∀ᶠ r in atTop, ∃ hn : NeZero (m r ^ k),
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
        bad.card * ⌊smoothR (m r)⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin d) (m r ^ k)) ∧
        (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
        (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
          receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep (chart i) (Q r) (label r) x, ∀ j a,
          ‖σ (sectionValue (chart i).U ((chart i).coord a) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤ H i := by
  intro p _ K _ _ _ A E I f d k exp Ω _ _ _ _ _ base S _ chart T _ _ l P H C period expC ker t u τ M v b size j q hk hb h allrows
  intro F primes m D hfield Q label point labels data
  have actual := atlasN7CpMarkedInput p E f exp chart l P H C period expC ker t u h allrows
    D hfield Q label point labels data
  filter_upwards [actual, Q484.FourierCut.chart_keep_scale (selected_scales hb h).1 hk
    ((d+1)*(2*C))] with r hr hsize
  obtain ⟨hn,div,hi,ho,hf,tube,recv⟩ := hr
  letI : NeZero (m r ^ k) := hn
  refine ⟨hn,div,hi,ho,hf,tube,?_⟩
  intro i σ
  obtain ⟨shift,bad,hbad,hbij,heq,hkeep⟩ := recv i σ
  exact ⟨shift,bad,hbad,hsize bad hbad,hbij,heq,hkeep⟩
end Q484.Main
