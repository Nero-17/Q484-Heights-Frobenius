import Q484.MixedFull.TorusJetJoint
import Q484.MixedFull.CenterCharacter
import Q484.MixedFull.TorusBeforeLift

namespace Q484.Mixed
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem u8MarkedTorusJointCost :
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.General Q484.Local Q484.Mixed Q484.Smooth MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F U T Ω : Type} [Field K] [Field F] [NumberField F] [Algebra K F] [Fintype U] [Fintype T]
    {A₀ : AbelianVariety K} {E : VectorExtension A₀} {N : ℕ} [NeZero N]
    [DecidableEq (FullGrid (U ⊕ T) N)] {d J : ℕ}
    (label : (U ⊕ T → ZMod N) →+ vectorPoints E T F)
    (χ : Ω → T → ℤ)
    (P : Ω → FullGrid (U ⊕ T) N → (Fin d → ℕ) → MvPolynomial (U ⊕ T) F)
    (W : Ω → FullGrid (U ⊕ T) N → Fin d → MvPolynomial (U ⊕ T) F)
    (trim : Matrix (JetIndex d J × FullGrid (U ⊕ T) N) (JetIndex d J × FullGrid (U ⊕ T) N) F)
    (cut D₁ D₂ : ℕ) (A H H₁ H₃ : ℝ)
    (_ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A)
    (_ : ∀ u y i, (W u y i).totalDegree ≤ D₂)
    (_ : jointEnvelope (K := F) (fun z => ∃ u y i m, (W u y i).coeff m = z) H)
    (_ : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁)
    (_ : jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (P u y j).coeff m = z) H₁)
    (_ : jointEnvelope (K := F) (fun z => ∃ i j, trim i j = z) H₃),
    let row := fun y : FullGrid (U ⊕ T) N => y.1.val
    let ζ := fun y : FullGrid (U ⊕ T) N => (label y.2.1).2.toMul
    let Q := fun u y j => torusJetPolynomial U (row y) N (ζ y) (χ u) (W u y) j cut
    let Y := JetIndex d J × FullGrid (U ⊕ T) N
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A)) +
      (J * (H + Real.log (2 * ((D₂ : ℝ) + 1) ^ Fintype.card (U ⊕ T))) + Real.log (J.factorial : ℝ)) +
      Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) * ((cut : ℝ) + 1) ^ Fintype.card (U ⊕ T)))
    jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧ ∃ m, (Q u y j).coeff m = z) H₂ ∧
    jointEnvelope (K := F) (fun z => ∃ u i j m,
      ((raw u * trim.map (C : F →+* MvPolynomial (U ⊕ T) F) : Matrix Y Y (MvPolynomial (U ⊕ T) F)) i j).coeff m = z)
      (H₁ + H₂ + Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card (U ⊕ T)) + H₃ + Real.log ((Fintype.card Y : ℝ) + 1)) := by
  classical
  intro K F U T Ω _ _ _ _ _ _ A₀ E N _ _ d J label χ P W trim cut D₁ D₂ A H H₁ H₃ hχ hw hW hp hP htrim
  intro row ζ Q Y raw H₂
  have hQ := torusJetPolynomialJoint J cut N D₂ A H row ζ χ W (NeZero.pos N)
    (fun y => y.1.isLt.le) (fun y i => labelCharacterRoot label y.2.1 i) hχ hw hW
  refine ⟨hQ, ?_⟩
  have hq : ∀ u y j, (∑ i, j i) ≤ J → (Q u y j).totalDegree ≤ cut+J*D₂ :=
    fun u y j hj => torusJetPolynomial_degree _ _ _ _ _ _ _ hj (hw u y)
  have env := productJetEnvelope P Q D₁ (cut+J*D₂) H₁ H₂ hp hq hP hQ
  exact trimEnvelope raw trim env htrim

end Q484.Mixed
