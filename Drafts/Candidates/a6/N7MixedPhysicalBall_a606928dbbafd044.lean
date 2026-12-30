import N7MixedGridPhaseBall
import Q484.ChartPhysical.MixedSourcePhase
import Q484.ChartPhysical.MixedSourceGenerators
import Q484.Readout.CorrectedCharacterJet
namespace Q484.MovingCompare
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.Readout Q484.ReceivingFull Q484.ChartPhysical Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.FourierCut Q484.Tubes Matrix MvPolynomial
open scoped CategoryTheory.MonObj Classical Matrix
set_option maxHeartbeats 3200000
theorem n7MixedPhysicalBall : open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.Readout Q484.ReceivingFull Q484.ChartPhysical Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.FourierCut Q484.Tubes Matrix MvPolynomial in
open scoped CategoryTheory.MonObj Classical Matrix in
∀ {n dim l m N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ a : Fin n → ℂ, exp (basis a) = 0 ↔ ∀ i, ∃ z : ℤ, a i = z)
    (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (z : Fin n ⊕ T → ℂ) (x : FullGrid (Fin n ⊕ T) N)
    (V : Matrix (Fin l) (Fin l) ℂ) (ξ : Fin l → ℂ)
    (w : BoundedFrequency l m) (rad ε : ℝ) {F : Type} [Field F] (τ : F →+* ℂ)
    (poly : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (hsize : ∑ j, ‖ξ j‖ * ‖symbolDirections V j‖ ≤ rad),
    let label := (torsionEquiv l N).symm (fullGridEquiv _ N x ∘ ιe)
    let center := complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N x ∘ ιe))
    let y := center + ∑ i, ξ i • symbolDirections V i
    let gen := mixedSourceGenerators (E := E) e ιe exp basis U C
    let approx := fun a => MvPolynomial.eval (gen a) (MvPolynomial.map τ poly) *
      Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe w) z a) *
      Complex.exp (pureTorusPhase e ιe w a)
    let h := mixedDirectionIndex e ιe
    let f := (∏ j : Option (Fin dim), character basis exp (sourceVectorFreq e ιe w j)
      (exp (basis (y ∘ mixedBlock e h j) + if j = none then y (h.symm (.inl ())) • U else 0))) *
      Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe w) z y) *
      Complex.exp (pureTorusPhase e ιe w y)
    let corrected := f * Complex.exp (MvPolynomial.eval (gen y)
      (additiveCorrection (-(sourceMarkCorrection e ιe basis U z w))))
    let ideal := (ZMod.stdAddChar (dotProduct (fun j => -(w.val j : ZMod N)) label) : ℂ) *
      Complex.exp (∑ j, (V *ᵥ (fun i => -(w.val i : ℂ))) j * ξ j)
    (∀ a ∈ Metric.closedBall center rad, ∀ j, AnalyticAt ℂ (fun b => gen b j) a) →
    (∀ a ∈ Metric.closedBall center rad, ‖approx a - Complex.exp (sourceModeLinear w a)‖ ≤ ε) →
    y ∈ Metric.closedBall center rad ∧ (∀ j, AnalyticAt ℂ (fun b => gen b j) y) ∧
      corrected = ideal ∧ ‖approx y - corrected‖ ≤ ε ∧ ‖approx y - ideal‖ ≤ ε := by
  classical
  intro n dim l m N _ T _ _ e ιe K _ _ A E ρ _ base C exp basis ker U z x V ξ w rad ε F _ τ poly hsize
  intro label center y gen approx h f corrected ideal han herr
  obtain ⟨hy, hp, he⟩ := Q484.ChartPhysical.n7MixedGridPhaseBall e ιe basis exp ker U z w x V ξ
    (fun _ => 0) rad ε hsize approx herr
  simp only [Int.cast_zero, show (fun _ : Fin l => (0 : ℂ)) =
    (0 : Fin l → ℂ) from rfl, add_zero] at hp
  have hcorr : MvPolynomial.eval (gen y)
      (additiveCorrection (-(sourceMarkCorrection e ιe basis U z w))) =
      sourceMarkCorrection e ιe basis U z w * y (h.symm (.inl ())) := by
    simp only [additiveCorrection, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, neg_neg] <;> rfl
  have hc : corrected = ideal := by
    refine Eq.trans ?_ hp
    dsimp only [corrected, f]
    rw [hcorr]
    exact (show ∀ a b c d : ℂ, a * b * c * d = a * d * b * c from by
      intros
      ring) _ _ _ _
  refine ⟨hy, han y hy, hc, ?_, he⟩
  rw [hc]
  exact he
end Q484.MovingCompare
