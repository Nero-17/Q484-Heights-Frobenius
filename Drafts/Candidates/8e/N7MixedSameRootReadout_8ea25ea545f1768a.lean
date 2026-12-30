import N7MixedPermutedReadoutInputs
import Q484.Readout.ShiftStandard
namespace Q484.QuantTheta
open Q484.JointCrystal Q484.Readout
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
theorem n7MixedSameRootReadout :
open CategoryTheory AlgebraicGeometry Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull Q484.QuantTheta Q484.JointCrystal Q484.FourierCut Q484.Smooth in
open scoped CategoryTheory.MonObj Classical in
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
    (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (torus : T → ℂ)
    (σ₀ : F →+* ℂ) (ζ : F) (hstd : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1),
    ∃ χ : Multiplicative (Fin l → ZMod N) → Multiplicative (Fin l → ZMod N) →* Fˣ,
    Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
    (∀ x y, (χ x y : F) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val) ∧
    ∀ (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ), (∀ x, τ x = σ (algebraMap F L (g x))) →
    ∃ κ : (ZMod N)ˣ, τ.toRingHom ζ = ZMod.stdAddChar κ.val ∧
    letI := vectorAction E T F
    let M := reindexUnit ιe (globalLetter label hi ho Q hf g)
    let row := fun x : Multiplicative (Fin l → ZMod N) =>
      Q484.JointCrystal.curveBoxTransport M.val M.isUnit x.toAdd
    let z : Fin n ⊕ T → ℂ := Sum.elim (t U) torus
    (∀ x : Multiplicative (Fin l → ZMod N), ∀ u : Fin l → ℤ,
      realPhase (Q484.FourierCut.gridPoint (Q484.FourierCut.torsionEquiv l N (row x))) u =
        τ.toRingHom (globalShiftChar χ (curveBoxDual M.val M.isUnit κ)
          (curveBoxDual_bijective M.val M.isUnit κ) (fun i => (u i : ZMod N)) x : F)) ∧
    (∀ i, z (.inl i) = t U i) ∧ (∀ i, z (.inr i) = torus i) ∧
    ∀ x : Multiplicative (Fin l → ZMod N),
      let y := mixedOrder ιe N x
      let c := fun j => (Q484.FourierCut.gridPoint (Q484.FourierCut.torsionEquiv l N (row x)) j : ℂ)
      let h := mixedDirectionIndex e ιe
      c (h.symm (.inl ())) = ((y.1.val : ℂ) / N) ∧
      ∀ j : Option (Fin dim), exp (basis (c ∘ mixedBlock e h j) +
        if j = none then c (h.symm (.inl ())) • U else 0) =
        restrictPoints E.total (embeddingArrow τ) (gridBlock Q label y (j.map e)).1 := by
  intro K F L _ _ _ _ _ _ _ _ A E V _ _ n dim l N _ T _ _ e ιe exp basis σ label hlab Q U hQ hi ho hf t torus σ₀ ζ hstd hroot
  have h₀ : σ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N) := by
    by_cases hn : N = 1
    · have hz : ζ = 1 := by simpa only [hn, pow_one] using hroot
      rw [hz, map_one, hn, Nat.cast_one, div_one, Complex.exp_two_pi_mul_I]
    · rw [hstd, ← shiftStandard (1 : ZMod N), ZMod.val_one'' hn, pow_one]
  obtain ⟨χ, hinj, hmul, hχ⟩ := curveBoxCharacter l σ₀ ζ hroot h₀
  refine ⟨χ, hinj, hmul, hχ, ?_⟩
  intro g τ hτ
  obtain ⟨κ, hκ, _⟩ := shiftStandardUnit σ₀ ζ hroot h₀ τ.toRingHom
  exact ⟨κ, hκ, n7MixedPermutedReadoutInputs e ιe exp basis σ label hlab Q U hQ hi ho hf
    t torus g τ hτ ζ κ hκ χ hχ⟩
end Q484.QuantTheta
