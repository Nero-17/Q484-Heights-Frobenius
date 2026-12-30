import Mathlib

open IsDedekindDomain HeightOneSpectrum

theorem Q484.n22CompletionInputs :
    ∀ (R F : Type*) [CommRing R] [IsDedekindDomain R] [CharZero R]
      [Field F] [Algebra R F] [IsFractionRing R F]
      (v : IsDedekindDomain.HeightOneSpectrum R) (p : ℕ) [Fact p.Prime]
      (_ : (p : R) ∈ v.asIdeal),
      CharZero (v.adicCompletionIntegers F) ∧
      CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) p := by
  intro R F _ _ _ _ _ _ v p hp hmem
  constructor
  · exact charZero_of_injective_algebraMap
      (FaithfulSMul.algebraMap_injective R (v.adicCompletionIntegers F))
  · apply (CharP.charP_iff_prime_eq_zero hp.out).2
    rw [← map_natCast (IsLocalRing.residue (v.adicCompletionIntegers F)),
        IsLocalRing.residue_eq_zero_iff,
        ← map_natCast (algebraMap R (v.adicCompletionIntegers F))]
    apply (Valuation.mem_maximalIdeal_iff (v.adicCompletion F)
      (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)))).2
    rw [algebraMap_adicCompletionIntegers_apply]
    exact lt_of_eq_of_lt
      (v.valuedAdicCompletion_eq_valuation (K := F) (p : R))
      ((v.valuation_lt_one_iff_mem (K := F) (p : R)).mpr hmem)
