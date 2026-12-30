import Mathlib
import Q484.CrystalFull.JetModelFive

open IsDedekindDomain IsLocalRing Q484.CrystalFull

set_option maxHeartbeats 1600000 in
theorem Q484.Crystal.n22MarkedJetInputs :
  ∀ (F : Type) [Field F] [NumberField F]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
  let O := ↥(v.adicCompletionIntegers F)
  let φ := algebraMap F (v.adicCompletion F)
  let ι := algebraMap O (v.adicCompletion F)
  ∀ (A B : WeierstrassCurve O) [A.IsElliptic]
    (E E₀ : WeierstrassCurve F) (w : WeierstrassCurve.VariableChange O)
    (b : WeierstrassCurve.VariableChange F),
    A.map ι = E.map φ → B.map ι = E₀.map φ →
    w.map ι = b.map φ →
    A.map (IsLocalRing.residue O) = (w • B).map (IsLocalRing.residue O) →
    (w • B).map ι = (b • E₀).map φ ∧
    ‖φ (b • E₀).Δ‖ = 1 ∧
    (∀ i, ‖φ (Q484.CrystalFull.jetModelCoeffs (b • E₀) i)‖ ≤ 1) ∧
    ∀ i, ‖φ (Q484.CrystalFull.jetModelCoeffs E i) -
      φ (Q484.CrystalFull.jetModelCoeffs (b • E₀) i)‖ < 1 := by
  intro F _ _ v O φ ι A B _ E E₀ w b hA hB hw hred
  have hgen : (w • B).map ι = (b • E₀).map φ := by
    rw [← WeierstrassCurve.map_variableChange, ← WeierstrassCurve.map_variableChange, hw, hB]
  have coeff_map {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
      (J : WeierstrassCurve R) (i : Fin 5) :
      g (jetModelCoeffs J i) = jetModelCoeffs (J.map g) i := by
    fin_cases i <;> rfl
  have integral (x : O) : ‖ι x‖ ≤ 1 := by
    exact Valued.toNormedField.norm_le_one_iff.mpr x.2
  have close (x y : O) (h : residue O x = residue O y) : ‖ι x - ι y‖ < 1 := by
    rw [← map_sub]
    apply Valued.toNormedField.norm_lt_one_iff.mpr
    have hn : ¬ IsUnit (x - y) := by
      intro hu
      exact ((residue_ne_zero_iff_isUnit _).mpr hu) (by rw [map_sub, h, sub_self])
    exact lt_of_le_of_ne (x - y).2 (fun he =>
      hn (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr he))
  have unitNorm (x : O) (h : IsUnit x) : ‖ι x‖ = 1 := by
    exact Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp h)
  refine ⟨hgen, ?_, ?_, ?_⟩
  · rw [← WeierstrassCurve.map_Δ, ← hgen, WeierstrassCurve.map_Δ]
    apply unitNorm
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [← WeierstrassCurve.map_Δ, ← hred]
    exact (A.map (residue O)).isUnit_Δ.ne_zero
  · intro i
    rw [coeff_map φ, ← hgen, ← coeff_map ι]
    exact integral _
  · intro i
    rw [coeff_map φ E, coeff_map φ (b • E₀), ← hA, ← hgen, ← coeff_map ι A,
      ← coeff_map ι (w • B)]
    apply close
    rw [coeff_map, coeff_map, hred]
