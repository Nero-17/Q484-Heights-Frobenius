import Q484.Main.TowerInput

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Filter Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option maxHeartbeats 4200000
theorem atlasN7CpTowerInput (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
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
    (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
    (D : ℕ → IntermediateField K Ω) (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin d → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (period : (Fin d → ℂ) ≃ₗ[ℂ] T) (expC : T →+ fieldRows E.total ℂ)
    (ker : ∀ z : Fin d → ℂ, expC (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : T ≃ₗ[ℂ] (Fin d → ℂ)) (u : T)
    (point : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (D r) Ω E.total (Q r)) =
      expC (((m r ^ k : ℕ) : ℂ)⁻¹ • u))
    (labels : ∀ᶠ r in atTop, ∀ x, towerPoints K Ω ℂ E.total
      (towerPoints K (D r) Ω E.total (label r x)) =
      periodValue (expC.comp period.toLinearMap.toAddMonoidHom) (m r ^ k) x)
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
    (rows : ∀ᶠ r in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin d → ZMod (m r ^ k)),
        bad.card * (m r ^ k)^2 ≤ 2*C * Nat.card (Fin d → ZMod (m r ^ k)) ∧
        ∀ x ∉ bad, rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (label r x)) ∧
          rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (j • Q r + label r x)))
    (blocks : (∀ᶠ r in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin d → ZMod (m r ^ k)),
        bad.card * (m r ^ k)^2 ≤ 2*C * Nat.card (Fin d → ZMod (m r ^ k)) ∧
        ∀ x ∉ bad, rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (label r x)) ∧
          rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (j • Q r + label r x))) →
    ∀ᶠ r in atTop, ∀ i : {i : I // Nonempty (f ⁻¹ᵁ U K i)}, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ (b : Fin d → ZMod (m r ^ k)) (bad : Finset (FullGrid (Fin d) (m r ^ k))),
      bad.card * (m r ^ k)^2 ≤ (d+1)*(2*C) * Nat.card (FullGrid (Fin d) (m r ^ k)) ∧
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • (l P))) ∧
      ∀ x ∉ bad, (∀ j, rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (gridBlock (Q r) (label r) x j))) ∧
        rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (label r x.2.1)) ∧
        rowBound E (chart i).U (chart i).coord (H i) (receivingPoints E σ (label r (x.2.1 + x.1.val • b)))) :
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
        (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
        (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
          receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • l P)) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep (chart i) (Q r) (label r) x, ∀ j a,
          ‖σ (sectionValue (chart i).U ((chart i).coord a) (gridBlock (Q r) (label r) x j).toMul.left (hx j))‖ ≤ H i := by
  filter_upwards [hm,point,labels,data,blocks rows] with r hpos hr hl hd h
  letI hn : NeZero (m r ^ k) := ⟨hpos.1.ne'⟩
  obtain ⟨hQ,hi,ho⟩ := hd
  have hf := divisionFixed E _ P (Q r) hQ
  refine ⟨hn,?_,hi,ho,hf,grid_tube E period expC ker t u (Q r) (label r) hi ho hf hr hl,?_⟩
  · apply towerPoints_injective K (D r) Ω E.total
    rw [map_nsmul,hQ]
    exact (restrict_base E (towerArrow K (D r) Ω) P).symm
  · intro i σ
    obtain ⟨b,bad,hbad,perm,split,hx⟩ := h i σ
    exact ⟨b,bad,hbad,perm,split,fun x hg =>
      grid_sections (chart i) σ (Q r) (label r) x (hx x hg).1⟩

#print axioms atlasN7CpTowerInput
end Q484.Main
