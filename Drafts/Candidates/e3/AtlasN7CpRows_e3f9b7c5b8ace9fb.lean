import Q484.Main.ReceivingBound
import Q484.Rank.ComplexPadic

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.Division Q484.Readout Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem atlasN7CpRows (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (cor : corpetModel) (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {d : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    (he : @ContinuousAt _ _ _ (Q484.Geometry.VectorExtension.ambientTopology (L := ℂ_[p]) E) exp 0)
    (h0 : exp 0 = 0) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ (v : Fin d → ℂ_[p]), ‖v‖ ≤ r →
      ∀ (N : ℕ), 0 < N → ¬ p ∣ N →
      ∀ {D : Type} [Field D] [Algebra K D] (σ : D →ₐ[K] ℂ_[p])
        (Q : E.ambientPoints D) (label : (Fin d → ZMod N) →+ E.ambientPoints D)
        (b : Fin d → ZMod N),
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q + label x) =
        receivingPoints E σ (label (x + j • b)) + exp (((j : ℂ_[p]) / (N : ℂ_[p])) • v)) →
      ∀ (j : ℕ) x, inChart ((projectAmbient E ℂ_[p]
        (receivingPoints E σ (label (x + j • b)))).toMul.left ≫ f) i →
        separatedAt E f i c (receivingPoints E σ (label (x + j • b))) ∧
        separatedAt E f i c (receivingPoints E σ (j • Q + label x)) := by
  obtain ⟨c,r,hc,hr,h⟩ :=
    uniform_receiving_disk E f p cor (Q484.Rank.complexPadic_dense p) hf i exp he h0
  refine ⟨c,r,hc,hr,?_⟩
  intro v hv N hN hp D _ _ σ Q label b split
  exact receiving_rows_separated E f i c v exp (h v hv N hN hp) σ Q label b split

#print axioms atlasN7CpRows
end Q484.Main
