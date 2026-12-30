import AtlasN7CpAll
import AtlasN7CpCount
import AtlasN7CpSelected
import AtlasN7CpTowerRows

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local Q484.Spread Q484.AddGauss MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option maxRecDepth 8192

theorem n7CpSameMarkAllPowers :
∀ (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K ℂ_[p])
    {d : ℕ} [Nonempty (Fin d)] (a : E.parameters (Fin d)) (hc : E.goodParameters a)
    (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    (cor : corpetModel) (hf : f ≫ projection I K = A.variety.hom)
    (he : @ContinuousAt _ _ _ (Q484.Geometry.VectorExtension.ambientTopology (L := ℂ_[p]) E) exp 0)
    (h0 : exp 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → ℂ_[p]) × (Fin d → ℂ_[p])), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (hd : HasFDerivAt (E.ambientCoord a ∘ exp) (ContinuousLinearMap.id ℂ_[p] (Fin d → ℂ_[p])) 0)
    (han : AnalyticAt ℂ_[p] (E.ambientCoord a ∘ exp) 0)
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [Algebra Ω ℂ_[p]] [IsScalarTower K Ω ℂ_[p]] 
    (hu : (baseChangeExtension Ω E).universal)
    (haΩ : (baseChangeExtension Ω E).goodParameters (changeChart Ω a))
    (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (hM : A.MilneFiniteFlat)
    (V : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → E.total.left.Opens)
    (hV : ∀ i, E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val) ≤ V i)
    (haff : ∀ i, IsAffineOpen (V i))
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type} [∀ i, Fintype (S i)]
    (X : ∀ i, S i → Γ(E.total.left,V i))
    (gen : ∀ i, Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,V i) (S i) _ _
        (Q484.Geometry.sectionAlgebra (A := E.total) (V i)) (X i)))
    (l : E.points →+ (Fin d → ℂ_[p]))
    (choose : ∀ W ∈ 𝓝 (0 : Fin d → ℂ_[p]),
      ∃ (P : E.points) (g : MvPolynomial (Fin d) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        exp (l P) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
        (∀ t : ℂ_[p], ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        ∀ N : ℕ, ¬ p ∣ N →
          N • exp ((N : ℂ_[p])⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
          ∀ j : ℕ, exp (((j : ℂ_[p]) / (N : ℂ_[p])) • l P) = j • exp ((N : ℂ_[p])⁻¹ • l P)),
    ∃ (H : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (C : ℕ), (∀ i, 0 < H i) ∧ ∀ W ∈ 𝓝 (0 : Fin d → ℂ_[p]),
      ∃ (P : E.points) (g : MvPolynomial (Fin d) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        exp (l P) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
        (∀ t : ℂ_[p], ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • exp ((N : ℂ_[p])⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
          ∀ j : ℕ, exp (((j : ℂ_[p]) / (N : ℂ_[p])) • l P) = j • exp ((N : ℂ_[p])⁻¹ • l P)) ∧
        ∀ (k : ℕ) (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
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
        ∀ x ∉ bad, rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r x)) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (j • Q r + label r x)) := by
  intro p hp K _ _ _ A E I _ f _ fw d _ a hc exp cor hf he h0 ha hd han Ω _ _ _ _ _ _ _ hu haΩ hclass hM V hV haff S _ X gen l choose
  classical
  have once := atlasN7CpTowerRows p E f fw a hc exp cor hf he h0 ha hd han
    (Ω := Ω) (k := 1) hu haΩ hclass hM V hV haff (S := S) X gen l choose (by
      intro fw' g hg hdim cor' hM'
      obtain ⟨c,radius,C,hc',hr,rows⟩ :=
        atlasN7CpSelected (Ω := Ω) (k := 1) p E f fw' g hg hdim exp cor'
          (fun hcor => atlasN7CpAll p E f hcor hf exp he h0)
          (fun input g' hg' hdim' {d'} exp' cor'' disk' =>
            atlasN7CpCount p E f input g' hg' hdim' exp' cor'' disk') hM'
      refine ⟨c,radius,C,hc',hr,?_⟩
      intro m hm D J P v hv hs hfield Q label data
      apply Filter.eventually_all.mpr
      intro i
      exact rows i.val i.property (P i) (v i) (hv i) (hs i) m hm D
        (hfield i) (Q i) (label i) (data i))
  obtain ⟨H,C,hH,mark⟩ := once
  refine ⟨H,C,hH,?_⟩
  intro W hW
  obtain ⟨P,g,hP,hg,hz,hl,small,div,rows⟩ := mark W hW
  refine ⟨P,g,hP,hg,hz,hl,small,div,?_⟩
  intro k m hm
  have prime : p.Prime := hp.out
  have unitStage := rows (fun r => m r ^ k) (by
    filter_upwards [hm] with r hr
    exact ⟨by simpa only [pow_one] using hr.1, fun h => hr.2 (prime.dvd_of_dvd_pow h)⟩)
  let towerConclusion : (ℕ → ℕ) → Prop := fun N => ∀
    (D : ℕ → IntermediateField K Ω)
    (hfield : ∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        N r • Q = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (N r) Q ∧
        (D r).fixingSubgroup = divStabilizer K Ω (N r) Q)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (N r)) →+ fieldRows E.total (D r))
    (data : ∀ᶠ r in atTop,
        N r • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), N r • y = 0 → ∃ x, label r x = y),
    ∀ᶠ r in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (N r),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((N r : ℕ) : ℂ_[p])) • l P)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin d → ZMod (N r)),
        bad.card * (N r)^2 ≤ 2*C * Nat.card (Fin d → ZMod (N r)) ∧
        ∀ x ∉ bad, rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r x)) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (j • Q r + label r x))
  have hindex : (fun r => (m r ^ k) ^ 1) = (fun r => m r ^ k) := funext fun r => pow_one _
  exact (congrArg towerConclusion hindex).mp unitStage
end Q484.Main
