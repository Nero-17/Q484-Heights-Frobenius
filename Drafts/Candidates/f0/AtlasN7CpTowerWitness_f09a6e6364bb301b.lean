import Q484.Main.ChosenGrid
import Q484.Rank.ComplexPadic

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local Q484.Spread Q484.AddGauss MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option maxRecDepth 8192

theorem atlasN7CpTowerWitness (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    {d k : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
    (V : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → E.total.left.Opens)
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type}
    (X : ∀ i, S i → Γ(E.total.left,V i))
    (l : E.points →+ (Fin d → ℂ_[p]))
    (towerData : ∀ (P : E.points) (N : ℕ → ℕ), (∀ᶠ r in atTop, 0 < N r) →
    ∃ (D : ℕ → IntermediateField K Ω) (Q : ∀ r, fieldRows E.total (D r))
      (label : ∀ r, (Fin d → ZMod (N r)) →+ fieldRows E.total (D r)),
      (∀ᶠ r in atTop, ∃ Y : fieldRows E.total Ω,
        N r • Y = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (N r) Y ∧
        (D r).fixingSubgroup = divStabilizer K Ω (N r) Y) ∧
      (∀ᶠ r in atTop,
        N r • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), N r • y = 0 → ∃ x, label r x = y))
    (rows : ∃ (H : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (C : ℕ), (∀ i, 0 < H i) ∧ ∀ W ∈ 𝓝 (0 : Fin d → ℂ_[p]),
      ∃ (P : E.points) (g : MvPolynomial (Fin d) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        exp (l P) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
        (∀ t : ℂ_[p], ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • exp ((N : ℂ_[p])⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
          ∀ j : ℕ, exp (((j : ℂ_[p]) / (N : ℂ_[p])) • l P) = j • exp ((N : ℂ_[p])⁻¹ • l P)) ∧
        ∀ (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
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
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (j • Q r + label r x))) :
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
  obtain ⟨H,C,hH,mark⟩ := rows
  refine ⟨H,C,hH,?_⟩
  intro W hW
  obtain ⟨P,g,hP,hg,hz,hl,small,hdiv,allrows⟩ := mark W hW
  refine ⟨P,g,hP,hg,hz,hl,small,hdiv,?_⟩
  intro m hm
  obtain ⟨D,Q,label,hfield,data⟩ :=
    towerData P (fun r => m r ^ k) (hm.mono fun _ h => h.1)
  exact ⟨D,Q,label,hfield,data,allrows m hm D hfield Q label data⟩

#print axioms atlasN7CpTowerWitness
end Q484.Main
