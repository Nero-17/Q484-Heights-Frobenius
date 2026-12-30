import Q484.Main.ReceivingBlocks

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option maxHeartbeats 4800000
theorem atlasN7CpReindex (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} (f : A.variety.left ⟶ space I K)
    {d : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    {Ω : Type} [Field Ω] [Algebra K Ω]
    (V : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → E.total.left.Opens)
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type}
    (X : ∀ i, S i → Γ(E.total.left,V i))
    (l : E.points →+ (Fin d → ℂ_[p])) (P : E.points)
    (H : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → ℝ) (C : ℕ)
    (unitRows : ∀ (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ 1 ∧ ¬ p ∣ m r)
    (D : ℕ → IntermediateField K Ω)
    (hfield : ∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        m r ^ 1 • Q = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (m r ^ 1) Q ∧
        (D r).fixingSubgroup = divStabilizer K Ω (m r ^ 1) Q)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ 1)) →+ fieldRows E.total (D r))
    (data : ∀ᶠ r in atTop,
        m r ^ 1 • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ 1 • y = 0 → ∃ x, label r x = y),
    ∀ᶠ r in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (m r ^ 1),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ 1 : ℕ) : ℂ_[p])) • l P)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin d → ZMod (m r ^ 1)),
        bad.card * (m r ^ 1)^2 ≤ 2*C * Nat.card (Fin d → ZMod (m r ^ 1)) ∧
        ∀ x ∉ bad, rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r x)) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (j • Q r + label r x))) :
    ∀ k : ℕ, ∀ (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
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
  simp only [pow_one] at unitRows
  intro k m hm D hfield Q label data
  have hp : p.Prime := Fact.out
  have good : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r ^ k :=
    hm.mono fun _ hr => ⟨hr.1, fun h => hr.2 (hp.dvd_of_dvd_pow h)⟩
  exact unitRows (fun r => m r ^ k) good D hfield Q label data

#print axioms atlasN7CpReindex
end Q484.Main
