import Q484.Main.SelectedReceiving
import Q484.Main.ReceivingCount
import Q484.Rank.ComplexPadic

open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem atlasN7CpSelected (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K ℂ_[p]) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    {d : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    (cor : corpetModel)
    (disk : corpetModel → ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ (i : I) (v : Fin d → ℂ_[p]), ‖v‖ ≤ r →
      ∀ (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (T : E.ambientPoints ℂ_[p]), N • T = 0 →
      inChart ((projectAmbient E ℂ_[p] T).toMul.left ≫ f) i →
      separatedAt E f i c T ∧ ∀ j : ℕ,
        separatedAt E f i c (T + exp (((j : ℂ_[p]) / (N : ℂ_[p])) • v)))
    (count : ∀ (fw : geometricIntersectionInput K ℂ_[p]) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    {d : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    (cor : corpetModel)
    (disk : corpetModel → ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ (i : I) (v : Fin d → ℂ_[p]), ‖v‖ ≤ r →
      ∀ (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (T : E.ambientPoints ℂ_[p]), N • T = 0 →
      inChart ((projectAmbient E ℂ_[p] T).toMul.left ≫ f) i →
      separatedAt E f i c T ∧ ∀ j : ℕ,
        separatedAt E f i c (T + exp (((j : ℂ_[p]) / (N : ℂ_[p])) • v))),
    ∃ (c r : ℝ) (C : ℕ), 0 < c ∧ 0 < r ∧
      ∀ i : I, Nonempty (f ⁻¹ᵁ U K i) → ∀ v : Fin d → ℂ_[p], ‖v‖ ≤ r →
      ∀ (N : ℕ) [NeZero N], ¬ p ∣ N →
      ∀ {F : Type} [Field F] [Algebra K F] (σ : F →ₐ[K] ℂ_[p])
        (Q : E.ambientPoints F) (label : (Fin d → ZMod N) →+ E.ambientPoints F)
        (b : Fin d → ZMod N), Function.Injective label →
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q + label x) =
        receivingPoints E σ (label (x + j • b)) + exp (((j : ℂ_[p]) / (N : ℂ_[p])) • v)) →
      ∀ j : ℕ, ∃ B : Finset (Fin d → ZMod N), B.card ≤ C * N^(2*(g-1)) ∧
        ∀ x ∉ B, separatedAt E f i c (receivingPoints E σ (label (x + j • b))) ∧
          separatedAt E f i c (receivingPoints E σ (j • Q + label x)))
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra Ω ℂ_[p]] [IsScalarTower K Ω ℂ_[p]] {k : ℕ}
    (hM : A.MilneFiniteFlat) :
    ∃ (c radius : ℝ) (C : ℕ), 0 < c ∧ 0 < radius ∧
    ∀ (i : I), Nonempty (f ⁻¹ᵁ U K i) → ∀ (P : E.points) (v : Fin d → ℂ_[p]), ‖v‖ ≤ radius →
    ∀ (hs : ∀ N : ℕ, ¬ p ∣ N →
        N • exp ((N : ℂ_[p])⁻¹ • v) = restrictPoints E.total (fieldPointArrow K ℂ_[p]) P ∧
        ∀ j : ℕ, exp (((j : ℂ_[p]) / (N : ℂ_[p])) • v) = j • exp ((N : ℂ_[p])⁻¹ • v))
    (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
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
    ∀ᶠ r in atTop, ∀ σ : D r →ₐ[K] ℂ_[p],
    ∃ b : Fin d → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + exp (((j : ℂ_[p]) / ((m r ^ k : ℕ) : ℂ_[p])) • v)) ∧
      ∀ j : ℕ, ∃ B : Finset (Fin d → ZMod (m r ^ k)),
        B.card ≤ 2 * (C * (m r ^ k)^(2*(g-1))) ∧
        ∀ x ∉ B, separatedAt E f i c (receivingPoints E σ (label r x)) ∧
          separatedAt E f i c (receivingPoints E σ (label r (x + j • b))) ∧
          separatedAt E f i c (receivingPoints E σ (j • Q r + label r x)) := by
  classical
  obtain ⟨c,radius,C,hc,hradius,hC⟩ := count fw g hg hdim exp cor disk
  refine ⟨c,radius,C,hc,hradius,?_⟩
  intro i hn P v hv hs m hm D hfield Q label data
  have hp : p.Prime := Fact.out
  filter_upwards [hm,data,selected_receiving E hM hp P v exp hs m hm D hfield Q label data]
    with r hr hd hspl
  intro σ
  haveI : NeZero (m r ^ k) := ⟨hr.1.ne'⟩
  obtain ⟨b,hb,hsplit,_⟩ := hspl σ
  refine ⟨b,hb,hsplit,?_⟩
  have prime : ¬ p ∣ m r ^ k := fun h => hr.2 (hp.dvd_of_dvd_pow h)
  have h := hC i hn v hv (m r ^ k) prime σ (Q r) (label r) b hd.2.1 hsplit
  intro j
  obtain ⟨B,hB,hzero⟩ := h 0
  obtain ⟨D',hD,hj⟩ := h j
  refine ⟨B ∪ D', ?_, ?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hB hD)
  intro x hx
  have hx' := not_or.mp (mt Finset.mem_union.mpr hx)
  exact ⟨by simpa only [zero_smul, add_zero] using (hzero x hx'.1).1, hj x hx'.2⟩

#print axioms atlasN7CpSelected
end Q484.Main
