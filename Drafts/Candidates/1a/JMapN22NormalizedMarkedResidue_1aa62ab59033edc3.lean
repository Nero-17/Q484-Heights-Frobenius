import JMapN22RationalJetJoin
import Q484.Crystal.TraceTransportRamified

open Q484.Crystal Q484.CrystalFull IsLocalRing

set_option maxHeartbeats 3000000 in
theorem Q484.Crystal.n22NormalizedMarkedResidue :
open Q484.Crystal Q484.CrystalFull IsLocalRing in
∀ (F : Type) [Field F] [NumberField F]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
  (L : Type) [NormedField L] [IsUltrametricDist L],
  let O := ↥(v.adicCompletionIntegers F)
  let S := ↥(traceTransportBall L)
  let ι := algebraMap O (v.adicCompletion F)
  let φ := algebraMap F (v.adicCompletion F)
  ∀ (g : v.adicCompletion F ≃+* L) (γ : O ≃+* S),
    (∀ x : O, (γ x : L) = g (ι x)) →
    (∀ x : v.adicCompletion F, ‖x‖ < 1 → ‖g x‖ < 1) →
    letI : IsLocalRing S := IsLocalRing.of_surjective (γ : O →+* S) γ.surjective
    let κ := IsLocalRing.ResidueField.mapEquiv γ
    let ψ := g.toRingHom.comp φ
    (∀ x : O, κ (residue O x) = residue S (γ x)) ∧
    ∀ a : WeierstrassCurve.VariableChange (ResidueField O),
      ∃ (w : WeierstrassCurve.VariableChange O) (b : WeierstrassCurve.VariableChange F),
        w.map (residue O) = a ∧ w.map ι = b.map φ ∧
        (w.map γ.toRingHom).map (residue S) = a.map κ.toRingHom ∧
        ∀ (A B : WeierstrassCurve O) [A.IsElliptic] (E E₀ : WeierstrassCurve F),
          A.map ι = E.map φ → B.map ι = E₀.map φ →
          a • (B.map (residue O)) = A.map (residue O) →
          let A' := A.map γ.toRingHom
          let B' := (w • B).map γ.toRingHom
          A'.map (traceTransportBall L).subtype = E.map ψ ∧
          B'.map (traceTransportBall L).subtype = (b • E₀).map ψ ∧
          A'.map (residue S) = (A.map (residue O)).map κ.toRingHom ∧
          B'.map (residue S) = A'.map (residue S) ∧
          ∀ j : Fin 5, residue S (jetModelCoeffs A' j - jetModelCoeffs B' j) = 0 ∧
            ‖ψ (jetModelCoeffs E j) - ψ (jetModelCoeffs (b • E₀) j)‖ < 1 := by
  intro F _ _ v L _ _ O S ι φ g γ hγ hsmall
  letI : IsLocalRing S := IsLocalRing.of_surjective (γ : O →+* S) γ.surjective
  let κ := IsLocalRing.ResidueField.mapEquiv γ
  let ψ := g.toRingHom.comp φ
  have hκ : ∀ x : O, κ (residue O x) = residue S (γ x) := by
    intro x
    exact IsLocalRing.ResidueField.map_residue (γ : O →+* S) x
  have hred : (residue S).comp γ.toRingHom = κ.toRingHom.comp (residue O) := by
    ext x
    exact (hκ x).symm
  have hgen : (traceTransportBall L).subtype.comp γ.toRingHom = g.toRingHom.comp ι := by
    ext x
    exact hγ x
  have red (J : WeierstrassCurve O) :
      (J.map γ.toRingHom).map (residue S) = (J.map (residue O)).map κ.toRingHom := by
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, hred]
  have gen (J : WeierstrassCurve O) (D : WeierstrassCurve F)
      (he : J.map ι = D.map φ) :
      (J.map γ.toRingHom).map (traceTransportBall L).subtype = D.map ψ := by
    rw [WeierstrassCurve.map_map, hgen, ← WeierstrassCurve.map_map, he,
      WeierstrassCurve.map_map]
  refine ⟨hκ, ?_⟩
  intro a
  obtain ⟨w, b, hw, hb, hmodels⟩ := n22RationalJetJoin F v a
  refine ⟨w, b, hw, hb, ?_, ?_⟩
  · rw [← hw, WeierstrassCurve.VariableChange.map_map,
      WeierstrassCurve.VariableChange.map_map, hred]
  · intro A B _ E E₀ hA hB ha
    obtain ⟨hr, hg, _, _, hclose⟩ := hmodels A B E E₀ hA hB ha
    let A' := A.map γ.toRingHom
    let B' := (w • B).map γ.toRingHom
    have same : B'.map (residue S) = A'.map (residue S) := by
      exact (red (w • B)).trans ((congrArg (fun J : WeierstrassCurve (ResidueField O) =>
        J.map κ.toRingHom) hr.symm).trans (red A).symm)
    refine ⟨gen A E hA, gen (w • B) (b • E₀) hg, red A, same, ?_⟩
    intro j
    constructor
    · have coeff (J : WeierstrassCurve S) :
          residue S (jetModelCoeffs J j) = jetModelCoeffs (J.map (residue S)) j := by
        fin_cases j <;> rfl
      change residue S (jetModelCoeffs A' j - jetModelCoeffs B' j) = 0
      rw [map_sub, coeff A', coeff B', same, sub_self]
    · have hs := hsmall _ (hclose j)
      rw [map_sub] at hs
      exact hs
