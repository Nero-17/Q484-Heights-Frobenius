import N7CpFixedNoneSampleBound
import N7CpDenseAtlasBound
import N7CpSameMarkAllPowers
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Readout Q484.Projection Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase Q484.PositiveSection Q484.Local Q484.AddChange Q484.Division Q484.AddGauss MvPolynomial
open scoped CategoryTheory.MonObj NumberField Classical
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem n7CpDenseAtlasAllPowers :
∀ (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)
    (projective : ProjectiveEmbedding A)
    (hggk : GGKComparison (K := K) A)
    (hsection : ∀ {m : ℕ} (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m), letI := Q484.Geometry.sectionAlgebra (A := A.variety) (u ⁻¹ᵁ U K i); ∀ q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i),
                     Q484.ChartFull.characterSection84 E u i q)
    (fw : geometricIntersectionInput K ℂ_[p])
    {d : ℕ} [Nonempty (Fin d)] (a : E.parameters (Fin d)) (hc : E.goodParameters a)
    (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    (cor : corpetModel)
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
    ∃ (m₀ : ℕ) (f : A.variety.left ⟶ space (Veronese.Coord (Fin m₀)) K),
      IsClosedImmersion f ∧ f ≫ projection (Veronese.Coord (Fin m₀)) K = A.variety.hom ∧
      ∃ hne : Nonempty (f ⁻¹ᵁ U K none),
    let J := {i : Veronese.Coord (Fin m₀) // Nonempty (f ⁻¹ᵁ U K i)}
    ∃ (V : J → E.total.left.Opens) (S : J → Type) (inst : ∀ i, Fintype (S i))
      (X : ∀ i, S i → Γ(E.total.left,V i)),
      (∀ i, E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i.val) = V i) ∧
      (∀ i, IsAffineOpen (V i)) ∧
      (∀ i, Function.Surjective (@MvPolynomial.aeval K Γ(E.total.left,V i) (S i) _ _
        (sectionAlgebra (A := E.total) (V i)) (X i))) ∧
      letI : ∀ i, Fintype (S i) := inst;
    ∃ (H : J → ℝ) (C : ℕ), (∀ i, 0 < H i) ∧ ∀ W ∈ 𝓝 (0 : Fin d → ℂ_[p]),
      ∃ (P : E.points) (g : MvPolynomial (Fin d) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        exp (l P) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
        (∀ t : ℂ_[p], ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • exp ((N : ℂ_[p])⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
          ∀ j : ℕ, exp (((j : ℂ_[p]) / (N : ℂ_[p])) • l P) = j • exp ((N : ℂ_[p])⁻¹ • l P)) ∧
        ∃ (r₀ : J → ℤ) (hx : ∀ i, pointSupport E.total (r₀ i • P).toMul ∈ V i),
        (∀ (params : E.parameters (Fin d)) (good : chartGood params),
          sampledModelBound (receivingRegular E (V ⟨none,hne⟩) (X ⟨none,hne⟩) (hx ⟨none,hne⟩)) params good P) ∧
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
    ∀ᶠ r in atTop, ∀ i : J, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin d → ZMod (m r ^ k)),
        bad.card * (m r ^ k)^2 ≤ 2*C * Nat.card (Fin d → ZMod (m r ^ k)) ∧
        ∀ x ∉ bad, rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r x)) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (j • Q r + label r x)) := by
  classical
  intro p _ K _ _ _ _ A E projective hggk hsection fw d _ a hc exp cor he h0 ha hd han Ω _ _ _ _ _ _ _ hu haΩ hclass hM l chooseMark
  obtain ⟨m₀,f,closed,hf,hne,Z,ρ,instρ,Y,hZ,haff,hgen,sample⟩ :=
    n7CpFixedNoneSampleBound E projective hggk hsection
  letI : IsClosedImmersion f := closed
  letI : Fintype ρ := instρ
  obtain ⟨V,S,inst,X,hV,aff,gen,charts⟩ :=
    n7CpDenseAtlasBound E f hne Z Y hZ haff hgen sample
  letI : ∀ i, Fintype (S i) := inst
  obtain ⟨H,C,hH,marks⟩ := n7CpSameMarkAllPowers p E f fw a hc exp cor hf he h0 ha hd han
    (Ω := Ω) hu haΩ hclass hM V (fun i => (hV i).le) aff (S := S) X gen l chooseMark
  refine ⟨m₀,f,closed,hf,hne,V,S,inst,X,hV,aff,gen,H,C,hH,?_⟩
  intro W hW
  obtain ⟨P,g,hP,hg,hzero,hexp,hsmall,hdiv,rows⟩ := marks W hW
  obtain ⟨r₀,hx,model,_⟩ := charts P hP
  exact ⟨P,g,hP,hg,hzero,hexp,hsmall,hdiv,r₀,hx,fun params good => model params good,rows⟩
end Q484.Main
