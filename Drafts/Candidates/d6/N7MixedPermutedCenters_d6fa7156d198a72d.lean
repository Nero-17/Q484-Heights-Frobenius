import Q484.QuantFull.MixedSourceCenter
import Q484.QuantFull.MixedActualBox
import Q484.JointCrystal.CurveBoxDual
import Q484.FourierCut.FamilyMap
namespace Q484.QuantTheta
open CategoryTheory AlgebraicGeometry Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

theorem n7MixedPermutedCenters : ∀ {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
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
    (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (torus : T → ℂ) (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ)
    (hτ : ∀ x, τ x = σ (algebraMap F L (g x))),
    letI := vectorAction E T F
    let M := reindexUnit ιe (globalLetter label hi ho Q hf g)
    let row := fun x : Multiplicative (Fin l → ZMod N) =>
      Q484.JointCrystal.curveBoxTransport M.val M.isUnit x.toAdd
    let z : Fin n ⊕ T → ℂ := Sum.elim (t U) torus
    Function.Bijective row ∧ (∀ a b, row (a * b) = row a + row b) ∧
    (∀ i, z (.inl i) = t U i) ∧ (∀ i, z (.inr i) = torus i) ∧
    ∀ x : Multiplicative (Fin l → ZMod N),
      let y := mixedOrder ιe N x
      let c := fun j => (Q484.FourierCut.gridPoint (Q484.FourierCut.torsionEquiv l N (row x)) j : ℂ)
      let h := mixedDirectionIndex e ιe
      c (h.symm (.inl ())) = τ ((y.1.val : F) / N) ∧
      ∀ j : Option (Fin dim), exp (basis (c ∘ mixedBlock e h j) +
        if j = none then c (h.symm (.inl ())) • U else 0) =
        restrictPoints E.total (embeddingArrow τ) (gridBlock Q label y (j.map e)).1 := by
  intro K F L _ _ _ _ _ _ _ _ A E V _ _ n dim l N _ T _ _ e ιe exp basis σ label hlab Q U hQ hi ho hf t torus g τ hτ
  letI := vectorAction E T F
  let M := reindexUnit ιe (globalLetter label hi ho Q hf g)
  let p := Q484.JointCrystal.curveBoxTransport M.val M.isUnit
  refine ⟨?_, fun a b => p.map_add a.toAdd b.toAdd, fun _ => rfl, fun _ => rfl, ?_⟩
  · constructor
    · intro a b hab
      exact congrArg Multiplicative.ofAdd (p.injective hab)
    · intro w
      exact ⟨Multiplicative.ofAdd (p.symm w), p.apply_symm_apply w⟩
  · intro x
    let y := mixedOrder ιe N x
    have he : Q484.FourierCut.torsionEquiv l N (p x.toAdd) =
        fullGridEquiv _ N (fullGridPerm label hi ho Q hf g y) ∘ ιe :=
      (mixedPerm ιe label hi ho Q hf g x).symm
    have hc := mixedSourceCenter e ιe exp basis σ label hlab Q U hQ hi ho hf g τ hτ y
    dsimp only
    change (Q484.FourierCut.gridPoint (Q484.FourierCut.torsionEquiv l N (p x.toAdd))
      ((mixedDirectionIndex e ιe).symm (.inl ())) : ℂ) = _ ∧ _
    constructor
    · rw [he, map_div₀, map_natCast, map_natCast]
      exact hc.1
    · have hpoints := hc.2
      rw [← he] at hpoints
      exact hpoints

end Q484.QuantTheta
