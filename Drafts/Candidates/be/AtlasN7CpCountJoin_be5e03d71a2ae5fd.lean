import AtlasN7CpAll
import AtlasN7CpCount

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem atlasN7CpCountJoin (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K ℂ_[p]) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (cor : corpetModel) (hf : f ≫ projection I K = A.variety.hom)
    {d : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    (he : @ContinuousAt _ _ _ (Q484.Geometry.VectorExtension.ambientTopology (L := ℂ_[p]) E) exp 0)
    (h0 : exp 0 = 0) :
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
  exact atlasN7CpCount p E f fw g hg hdim exp cor
    (fun hcor => atlasN7CpAll p E f hcor hf exp he h0)

#print axioms atlasN7CpCountJoin
end Q484.Main
