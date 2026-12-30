import Q484.Main.ReceivingCount
import Q484.Rank.ComplexPadic

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem atlasN7CpCount (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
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
        separatedAt E f i c (T + exp (((j : ℂ_[p]) / (N : ℂ_[p])) • v))) :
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
          separatedAt E f i c (receivingPoints E σ (j • Q + label x)) := by
  classical
  obtain ⟨c,r,hc,hr,good⟩ := disk cor
  choose C bound using fun i : {i : I // Nonempty (f ⁻¹ᵁ U K i)} =>
    receiving_count E f fw i.val i.property g hg hdim
  refine ⟨c,r,Finset.univ.sup C,hc,hr,?_⟩
  intro i hi v hv N inst hp F _ _ σ Q label b inj split j
  obtain ⟨B,hB,hx⟩ := bound ⟨i,hi⟩ N c v exp σ Q label b inj
    (good i v hv N (Nat.pos_of_ne_zero (NeZero.ne N)) hp) split j
  exact ⟨B,hB.trans (Nat.mul_le_mul_right _ (Finset.le_sup (f := C)
    (Finset.mem_univ (⟨i,hi⟩ : {i : I // Nonempty (f ⁻¹ᵁ U K i)})))),hx⟩

#print axioms atlasN7CpCount
end Q484.Main
