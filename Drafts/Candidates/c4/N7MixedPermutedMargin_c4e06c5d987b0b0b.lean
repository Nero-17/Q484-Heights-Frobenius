import N7MixedPermutedCenters
import Q484.ChartPhysical.MixedSourceInterior
namespace Q484.QuantTheta
open CategoryTheory AlgebraicGeometry Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull Q484.Tubes Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
theorem n7MixedPermutedMargin :
∀ {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (exp : V →+ fieldRows E.total ℂ) (basis : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F) (U : V)
    (hQ : restrictPoints E.total (embeddingArrow σ) (vectorTower E T F L Q).1 = exp ((N:ℂ)⁻¹ • U))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ)
    (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    {Idx : Type} [Fintype Idx] (proj : A.variety.left ⟶ space Idx K) (idx : Idx)
    (eta R : ℝ) (heta : 0 < eta)
    (bad : Finset (FullGrid (Fin n ⊕ T) N)) (S : Set (Fin l → ℝ))
    (hc : bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N))
    (hdist : ∀ site ∉ bad, 3 * (8 * eta) ≤ Metric.infDist
      (Q484.FourierCut.gridPoint (fullGridEquiv _ N site ∘ ιe)) Sᶜ)
    (h₂ : ∀ y ∈ S, ∀ a : Option (Fin dim), 8 * eta ≤ projectiveNorm (projectPoint E proj
      (exp (basis (complexify y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
        if a = none then complexify y ((mixedDirectionIndex e ιe).symm (.inl ())) • U else 0))) idx),
    letI := vectorAction E T F
    let perm := (mixedOrder ιe N).trans (fullGridPerm label hi ho Q hf g)
    let skipped := bad.map perm.symm.toEmbedding
    let M := reindexUnit ιe (globalLetter label hi ho Q hf g)
    let row := fun x : Multiplicative (Fin l → ZMod N) =>
      Q484.JointCrystal.curveBoxTransport M.val M.isUnit x.toAdd
    skipped.card = bad.card ∧
    skipped.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
    (∀ x, x ∈ skipped ↔ perm x ∈ bad) ∧
    ∀ x, x ∉ skipped →
      let p := Q484.FourierCut.gridPoint (Q484.FourierCut.torsionEquiv l N (row x))
      24 * eta ≤ Metric.infDist p Sᶜ ∧ p ∈ S ∧
      ∀ j : Option (Fin dim), 8 * eta ≤ projectiveNorm (projectPoint E proj
        (restrictPoints E.total (embeddingArrow τ)
          (gridBlock Q label (mixedOrder ιe N x) (j.map e)).1)) idx := by
  intro K F L _ _ _ _ _ _ _ _ A E V _ _ n dim l N _ T _ _ e ιe exp basis σ label hlab Q U hQ hi ho hf g τ hτ Idx _ proj idx eta R heta bad S hc hdist h₂
  letI := vectorAction E T F
  intro perm skipped M row
  have hcard : skipped.card = bad.card := Finset.card_map perm.symm.toEmbedding
  have hmem (x) : x ∈ skipped ↔ perm x ∈ bad := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      simpa using hy
    · intro hx
      exact Finset.mem_map.mpr ⟨perm x, hx, perm.symm_apply_apply x⟩
  refine ⟨hcard, by rw [hcard]; exact hc, hmem, ?_⟩
  intro x hx p
  have hsite : perm x ∉ bad := fun h => hx ((hmem x).mpr h)
  have he : Q484.FourierCut.torsionEquiv l N (row x) =
      fullGridEquiv _ N (perm x) ∘ ιe :=
    (mixedPerm ιe label hi ho Q hf g x).symm
  have hd : 24 * eta ≤ Metric.infDist p Sᶜ := by
    unfold p
    rw [he]
    linarith only [hdist (perm x) hsite]
  have hs : p ∈ S := by
    by_contra hn
    have hz := Metric.infDist_zero_of_mem (show p ∈ Sᶜ from hn)
    linarith only [hz, hd, heta]
  refine ⟨hd,hs,?_⟩
  intro j
  have hp := (n7MixedPermutedCenters e ιe exp basis σ label hlab Q U hQ hi ho hf
    basis.symm (fun _ => 0) g τ hτ).2.2.2.2 x
  rw [← hp.2 j]
  exact h₂ p hs j

end Q484.QuantTheta
