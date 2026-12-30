import JMapN22RationalJetJoin

set_option maxHeartbeats 1600000 in
theorem Q484.Crystal.n22NormalizedRationalJet :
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
        ∀ (L : Type) [NormedField L] (g : v.adicCompletion F →+* L),
            (∀ x, ‖g x‖ ≤ 1 ↔ ‖x‖ ≤ 1) →
            (∀ x, ‖g x‖ < 1 ↔ ‖x‖ < 1) →
            let ψ := g.comp φ
            A.map (g.comp ι) = E.map ψ ∧
            (w • B).map (g.comp ι) = (b • E₀).map ψ ∧
            ‖ψ E.Δ‖ = 1 ∧ ‖ψ (b • E₀).Δ‖ = 1 ∧
            (∀ i, ‖ψ (Q484.CrystalFull.jetModelCoeffs E i)‖ ≤ 1) ∧
            (∀ i, ‖ψ (Q484.CrystalFull.jetModelCoeffs (b • E₀) i)‖ ≤ 1) ∧
            ∀ i, ‖ψ (Q484.CrystalFull.jetModelCoeffs E i) -
              ψ (Q484.CrystalFull.jetModelCoeffs (b • E₀) i)‖ < 1 := by
  intro F _ _ v O φ ι a
  obtain ⟨w, b, hw, hb, H⟩ := Q484.Crystal.n22RationalJetJoin F v a
  refine ⟨w, b, hw, hb, ?_⟩
  intro A B _ E E₀ hA hB ha
  obtain ⟨hred, hgen, hunit, hc, hclose⟩ := H A B E E₀ hA hB ha
  refine ⟨hred, hgen, ?_⟩
  intro L _ g hle hlt ψ
  have transfer (x : v.adicCompletion F) (h : ‖x‖ = 1) : ‖g x‖ = 1 := by
    apply le_antisymm ((hle x).mpr h.le)
    exact le_of_not_gt (fun hh => (not_lt_of_ge h.ge) ((hlt x).mp hh))
  have hΔ : ‖φ E.Δ‖ = 1 := by
    rw [← WeierstrassCurve.map_Δ, ← hA, WeierstrassCurve.map_Δ]
    exact Valued.toNormedField.norm_eq_one_iff.mpr
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp
        A.isUnit_Δ)
  have coeff_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
      (J : WeierstrassCurve R) (i : Fin 5) :
      f (Q484.CrystalFull.jetModelCoeffs J i) =
        Q484.CrystalFull.jetModelCoeffs (J.map f) i := by
    fin_cases i <;> rfl
  refine ⟨?_, ?_, transfer _ hΔ, transfer _ hunit, ?_, ?_, ?_⟩
  · exact congrArg (fun J : WeierstrassCurve (v.adicCompletion F) => J.map g) hA
  · exact congrArg (fun J : WeierstrassCurve (v.adicCompletion F) => J.map g) hgen
  · intro i
    apply (hle (φ (Q484.CrystalFull.jetModelCoeffs E i))).mpr
    rw [coeff_map φ, ← hA, ← coeff_map ι]
    exact Valued.toNormedField.norm_le_one_iff.mpr (Q484.CrystalFull.jetModelCoeffs A i).2
  · intro i
    exact (hle _).mpr (hc i)
  · intro i
    have h := (hlt _).mpr (hclose i)
    rw [map_sub] at h
    exact h
