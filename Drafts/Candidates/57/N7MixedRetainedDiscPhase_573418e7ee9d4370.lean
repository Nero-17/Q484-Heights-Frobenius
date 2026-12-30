import N7NegativePhaseTranslate
import Q484.ChartPhysical.MixedSourcePhase
import Q484.ChartPhysical.MixedSourceGenerators
import Q484.Readout.CorrectedCharacterJet
namespace Q484.MovingCompare
open Q484.Mixed CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.Readout Q484.ReceivingFull Q484.ChartPhysical Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.FourierCut Q484.Tubes Matrix MvPolynomial
open scoped CategoryTheory.MonObj Classical Matrix
set_option maxHeartbeats 3200000
theorem n7MixedRetainedDiscPhase : open Q484.Mixed CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.Readout Q484.ReceivingFull Q484.ChartPhysical Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.FourierCut Q484.Tubes Matrix MvPolynomial in
open scoped CategoryTheory.MonObj Classical Matrix in
∀ {n dim l m N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ a : Fin n → ℂ, exp (basis a) = 0 ↔ ∀ i, ∃ z : ℤ, a i = z)
    (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (z : Fin n ⊕ T → ℂ) (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (hz : ∀ i, z (.inl i) = t U i)
    (label : Fin l → ZMod N) (s : ℂ) (points : Option (Fin dim) → fieldRows E.total ℂ)
    (w : BoundedFrequency l m),
    let center := fun j => (Q484.FourierCut.gridPoint (torsionEquiv l N label) j : ℂ)
    let h := mixedDirectionIndex e ιe
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let V := ((periodDiagonal (2 * Real.pi * Complex.I) ((2 * Real.pi * Complex.I) •
      period Ψ (2 * Real.pi * Complex.I)⁻¹) * jetMatrix z).submatrix ιe ιe)ᵀ
    center (h.symm (.inl ())) = s →
    (∀ j, exp (basis (center ∘ mixedBlock e h j) +
      if j = none then center (h.symm (.inl ())) • U else 0) = points j) →
    ∀ ξ : Fin l → ℂ,
    let y := center + ∑ i, ξ i • symbolDirections V i
    let coords := Sum.elim (fun _ : Unit => s + ξ (h.symm (.inl ())))
      (fun ji : Option (Fin dim) × ρ => sectionAt C (C.coord ji.2)
        (points ji.1 + exp (t.symm (ξ ∘ mixedBlock e h ji.1))))
    let f := (∏ j : Option (Fin dim), character basis exp (sourceVectorFreq e ιe w j)
      (exp (basis (y ∘ mixedBlock e h j) + if j = none then y (h.symm (.inl ())) • U else 0))) *
      Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe w) z y) *
      Complex.exp (pureTorusPhase e ιe w y)
    mixedSourceGenerators (E := E) e ιe exp basis U C y = coords ∧
    f * Complex.exp (MvPolynomial.eval coords (additiveCorrection (-(sourceMarkCorrection e ιe basis U z w))) -
      ∑ j, (V *ᵥ (fun i => -(w.val i : ℂ))) j * ξ j) =
      ZMod.stdAddChar (dotProduct (fun j => -(w.val j : ZMod N)) label) := by
  classical
  intro n dim l m N _ T _ _ e ιe K _ _ A E ρ _ base C exp basis ker U z t hz label s points w
  intro center h Ψ V hs hp ξ y coords f
  have hcoords : mixedSourceGenerators (E := E) e ιe exp basis U C y = coords :=
    mixedSourceGenerators_shift (E := E) e ιe exp basis U C t z hz ξ center s points hs hp
  refine ⟨hcoords, ?_⟩
  have hcorr : MvPolynomial.eval coords
      (additiveCorrection (-(sourceMarkCorrection e ιe basis U z w))) =
      sourceMarkCorrection e ιe basis U z w * y (h.symm (.inl ())) := by
    rw [← hcoords]
    simp only [additiveCorrection, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, neg_neg] <;> rfl
  have hprod : f * Complex.exp (sourceMarkCorrection e ιe basis U z w * y (h.symm (.inl ()))) =
      Complex.exp (sourceModeLinear w y) := by
    refine Eq.trans ?_ (mixedSourcePhase e ιe basis exp ker U z w y)
    unfold f
    exact (show ∀ a b c d : ℂ, a * b * c * d = a * d * b * c from by
      intros
      ring) _ _ _ _
  have hphase := n7NegativePhaseTranslate w label V ξ (fun _ => 0)
  dsimp only at hphase
  simp only [Int.cast_zero, show (fun _ : Fin l => (0 : ℂ)) =
    (0 : Fin l → ℂ) from rfl, add_zero] at hphase
  rw [hcorr, Complex.exp_sub, ← mul_div_assoc, hprod, ← Complex.exp_sub]
  exact hphase
end Q484.MovingCompare
