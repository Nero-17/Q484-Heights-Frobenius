import AtlasN7CpAll
import AtlasN7CpCount
import AtlasN7CpSelected

open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem atlasN7CpTower (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K ℂ_[p]) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    {d : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    (cor : corpetModel)
    (hf : f ≫ projection I K = A.variety.hom)
    (he : @ContinuousAt _ _ _ (Q484.Geometry.VectorExtension.ambientTopology (L := ℂ_[p]) E) exp 0)
    (h0 : exp 0 = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra Ω ℂ_[p]] [IsScalarTower K Ω ℂ_[p]] {k : ℕ}
    (hM : A.MilneFiniteFlat) :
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
          separatedAt E f i.val c (receivingPoints E σ (j • Q i r + label i r x)) := by
  classical
  obtain ⟨c,radius,C,hc,hr,rows⟩ :=
    atlasN7CpSelected (Ω := Ω) (k := k) p E f fw g hg hdim exp cor
      (fun hcor => atlasN7CpAll p E f hcor hf exp he h0)
      (fun fw' g' hg' hdim' {d'} exp' cor' disk' =>
        atlasN7CpCount p E f fw' g' hg' hdim' exp' cor' disk') hM
  refine ⟨c,radius,C,hc,hr,?_⟩
  intro m hm D
  dsimp only
  intro P v hv hs hfield Q label data
  apply Filter.eventually_all.mpr
  intro i
  exact rows i.val i.property (P i) (v i) (hv i) (hs i) m hm D (hfield i)
    (Q i) (label i) (data i)

#print axioms atlasN7CpTower
end Q484.Main
