import Q484.Main.ReceivingBound
import Q484.Rank.ComplexPadic

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.Division Q484.Readout Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem atlasN7CpAll (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ_[p]] {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (cor : corpetModel) (hf : f ≫ projection I K = A.variety.hom)
    {d : ℕ} (exp : (Fin d → ℂ_[p]) → E.ambientPoints ℂ_[p])
    (he : @ContinuousAt _ _ _ (Q484.Geometry.VectorExtension.ambientTopology (L := ℂ_[p]) E) exp 0)
    (h0 : exp 0 = 0) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ (i : I) (v : Fin d → ℂ_[p]), ‖v‖ ≤ r →
      ∀ (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (T : E.ambientPoints ℂ_[p]), N • T = 0 →
      inChart ((projectAmbient E ℂ_[p] T).toMul.left ≫ f) i →
      separatedAt E f i c T ∧ ∀ j : ℕ,
        separatedAt E f i c (T + exp (((j : ℂ_[p]) / (N : ℂ_[p])) • v)) := by
  classical
  by_cases h : Nonempty I
  · choose c r hc hr bound using fun i : I =>
      uniform_receiving_disk E f p cor (Q484.Rank.complexPadic_dense p) hf i exp he h0
    have hu : (Finset.univ : Finset I).Nonempty := ⟨h.some, Finset.mem_univ _⟩
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ c hu
    obtain ⟨b,_,hb⟩ := Finset.exists_min_image Finset.univ r hu
    refine ⟨c a,r b,hc a,hr b,?_⟩
    intro i v hv N hN hp T ht hi
    have lower : ∀ Y : E.ambientPoints ℂ_[p], separatedAt E f i (c i) Y →
        separatedAt E f i (c a) Y :=
      fun _ hy => ⟨hy.1, fun z hz => (ha i (Finset.mem_univ i)).trans (hy.2 z hz)⟩
    obtain ⟨hT,hj⟩ := bound i v (hv.trans (hb i (Finset.mem_univ i))) N hN hp T ht hi
    exact ⟨lower _ hT, fun j => lower _ (hj j)⟩
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun i => (h ⟨i⟩).elim⟩

#print axioms atlasN7CpAll
end Q484.Main
