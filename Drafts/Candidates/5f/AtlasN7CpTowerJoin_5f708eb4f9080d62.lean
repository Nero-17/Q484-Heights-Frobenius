import AtlasN7CpTowerData
import AtlasN7CpTowerRows
import AtlasN7CpTowerWitness

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local Q484.Spread Q484.AddGauss MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option maxRecDepth 8192

theorem atlasN7CpTowerJoin (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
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
    [Algebra Ω ℂ_[p]] [IsScalarTower K Ω ℂ_[p]] {k : ℕ}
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
          ∀ j : ℕ, exp (((j : ℂ_[p]) / (N : ℂ_[p])) • l P) = j • exp ((N : ℂ_[p])⁻¹ • l P))
    [IsAlgClosure K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {T : Type} [AddCommGroup T] [Module ℂ T]
    (e : (Fin d → ℂ) ≃ₗ[ℂ] T) (expC : T →+ fieldRows E.total ℂ)
    (onto : Function.Surjective expC)
    (ker : ∀ z : Fin d → ℂ, expC (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (tower : geometricIntersectionInput K ℂ_[p] → ∀ (g : ℕ), 0 < g →
      Module.finrank K (lieSpace A.variety A.origin) = g → corpetModel → A.MilneFiniteFlat →
    ∃ (c radius : ℝ) (C : ℕ), 0 < c ∧ 0 < radius ∧
    ∀ (m : ℕ → ℕ), (∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r) →
    ∀ (D : ℕ → IntermediateField K Ω),
    let J := {i : I // Nonempty (f ⁻¹ᵁ U K i)}
    ∀ (P : J → E.points) (v : J → Fin d → ℂ_[p]),
    (∀ i, ‖v i‖ ≤ radius) →
    (∀ i (N : ℕ), ¬ p ∣ N →
      N • exp ((N : ℂ_[p])⁻¹ • v i) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) (P i) ∧
      ∀ j : ℕ, exp (((j : ℂ_[p]) / (N : ℂ_[p])) • v i) = j • exp ((N : ℂ_[p])⁻¹ • v i)) →
    (∀ i, ∀ᶠ r in atTop, ∃ Y : fieldRows E.total Ω,
      m r ^ k • Y = restrictPoints E.total (fieldPointArrow K Ω) (P i) ∧
      D r = levelField (m r ^ k) Y ∧
      (D r).fixingSubgroup = divStabilizer K Ω (m r ^ k) Y) →
    ∀ (Q : J → ∀ r, fieldRows E.total (D r))
      (label : J → ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r)),
    (∀ i, ∀ᶠ r in atTop,
      m r ^ k • towerPoints K (D r) Ω E.total (Q i r) = restrictPoints E.total (fieldPointArrow K Ω) (P i) ∧
      Function.Injective (label i r) ∧
      ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label i r x = y) →
    ∀ᶠ r in atTop, ∀ i : J, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q i r + label i r x) =
        receivingPoints E σ (label i r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • v i)) ∧
      ∀ j : ℕ, ∃ B : Finset (Fin d → ZMod (m r ^ k)),
        B.card ≤ 2 * (C * (m r ^ k)^(2*(g-1))) ∧
        ∀ x ∉ B, separatedAt E f i.val c (receivingPoints E σ (label i r x)) ∧
          separatedAt E f i.val c (receivingPoints E σ (label i r (x + j • b))) ∧
          separatedAt E f i.val c (receivingPoints E σ (j • Q i r + label i r x))) :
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
        ∀ (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r),
    ∃ (D : ℕ → IntermediateField K Ω) (Q : ∀ r, fieldRows E.total (D r))
      (label : ∀ r, (Fin d → ZMod ((m r ^ k))) →+ fieldRows E.total (D r)),
      (∀ᶠ r in atTop, ∃ Y : fieldRows E.total Ω,
        (m r ^ k) • Y = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField ((m r ^ k)) Y ∧
        (D r).fixingSubgroup = divStabilizer K Ω ((m r ^ k)) Y) ∧
      (∀ᶠ r in atTop,
        (m r ^ k) • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), (m r ^ k) • y = 0 → ∃ x, label r x = y) ∧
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
  exact atlasN7CpTowerWitness p E f (k := k) exp (Ω := Ω) V X l
    (fun P N hN => atlasN7CpTowerData Ω E P N hN hM e expC onto ker)
    (atlasN7CpTowerRows p E f fw a hc exp cor hf he h0 ha hd han (Ω := Ω)
      (k := k) hu haΩ hclass hM V hV haff X gen l choose tower)

#print axioms atlasN7CpTowerJoin
end Q484.Main
