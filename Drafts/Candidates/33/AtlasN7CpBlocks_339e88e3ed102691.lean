import Q484.Main.ReceivingBlocks

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option maxHeartbeats 4200000
theorem atlasN7CpBlocks (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} (f : A.variety.left ⟶ space I K)
    {d k : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    {Ω : Type} [Field Ω] [Algebra K Ω]
    (V : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → E.total.left.Opens)
    {S : {i : I // Nonempty (f ⁻¹ᵁ U K i)} → Type}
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
          rowBound E (V i) (X i) (H i) (receivingPoints E σ (j • Q r + label r x))) :
    ∀ᶠ r in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ (b : Fin d → ZMod (m r ^ k)) (bad : Finset (FullGrid (Fin d) (m r ^ k))),
      bad.card * (m r ^ k)^2 ≤ (d+1)*(2*C) * Nat.card (FullGrid (Fin d) (m r ^ k)) ∧
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • (l P))) ∧
      ∀ x ∉ bad, (∀ j, rowBound E (V i) (X i) (H i) (receivingPoints E σ (gridBlock (Q r) (label r) x j))) ∧
        rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r x.2.1)) ∧
        rowBound E (V i) (X i) (H i) (receivingPoints E σ (label r (x.2.1 + x.1.val • b))) := by
  filter_upwards [hm, rows] with r hr hrows
  letI : NeZero (m r ^ k) := ⟨hr.1.ne'⟩
  intro i σ
  obtain ⟨b,hb,split,slices⟩ := hrows i σ
  choose bad hbad bounds using fun a : Fin (m r ^ k) => slices a.val
  obtain ⟨S,hS,keep⟩ := grid_discard bad (2*C) hbad
  refine ⟨b,S,hS,hb,split,?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := bounds x.1 x.2.1 (keep x hx none)
  refine ⟨?_,h₁,h₂⟩
  rintro (_ | j)
  · exact h₃
  · exact (bounds x.1 (x.2.2 j) (keep x hx (some j))).1

#print axioms atlasN7CpBlocks
end Q484.Main
