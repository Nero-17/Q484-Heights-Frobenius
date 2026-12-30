import JMapN22RationalMarkedLift
import JMapN22MarkedJetInputs

theorem Q484.Crystal.n22RationalJetJoin :
  ∀ (F : Type) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
    let O := ↥(v.adicCompletionIntegers F)
    let φ := algebraMap F (v.adicCompletion F)
    let ι := algebraMap O (v.adicCompletion F)
    ∀ a : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField O),
      ∃ (w : WeierstrassCurve.VariableChange O) (b : WeierstrassCurve.VariableChange F),
        w.map (IsLocalRing.residue O) = a ∧
        w.map ι = b.map φ ∧
        ∀ (A B : WeierstrassCurve O) [A.IsElliptic] (E E₀ : WeierstrassCurve F),
          A.map ι = E.map φ → B.map ι = E₀.map φ →
          a • (B.map (IsLocalRing.residue O)) = A.map (IsLocalRing.residue O) →
          A.map (IsLocalRing.residue O) = (w • B).map (IsLocalRing.residue O) ∧
          (w • B).map ι = (b • E₀).map φ ∧
          ‖φ (b • E₀).Δ‖ = 1 ∧
          (∀ i, ‖φ (Q484.CrystalFull.jetModelCoeffs (b • E₀) i)‖ ≤ 1) ∧
          ∀ i, ‖φ (Q484.CrystalFull.jetModelCoeffs E i) -
            φ (Q484.CrystalFull.jetModelCoeffs (b • E₀) i)‖ < 1 := by
  intro F _ _ v O φ ι a
  obtain ⟨w, b, hw, hb, hred⟩ := Q484.Crystal.n22RationalMarkedLift F v a
  refine ⟨w, b, hw, hb, ?_⟩
  intro A B _ E E₀ hA hB ha
  have hAB := hred A B ha
  exact ⟨hAB, Q484.Crystal.n22MarkedJetInputs F v A B E E₀ w b hA hB hb hAB⟩
