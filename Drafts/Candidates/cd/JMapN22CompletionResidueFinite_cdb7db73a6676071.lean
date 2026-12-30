import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

open IsDedekindDomain IsLocalRing NumberField

theorem Q484.n22CompletionResidueFinite (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) := by
  let O := v.adicCompletionIntegers F
  let f := (residue O).comp (algebraMap (𝓞 F) O)
  have hz (x : O) (hx : Valued.v (x : v.adicCompletion F) < 1) : residue O x = 0 := by
    rw [residue_eq_zero_iff]
    change ¬ IsUnit x
    exact fun hu => hx.ne (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu)
  have hker : ∀ a ∈ v.asIdeal, f a = 0 := by
    intro a ha
    apply hz
    change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) < 1
    exact lt_of_eq_of_lt (v.valuedAdicCompletion_eq_valuation (K := F) a)
      ((v.valuation_lt_one_iff_mem (K := F) a).mpr ha)
  have : Finite ((𝓞 F) ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  refine Finite.of_surjective (Ideal.Quotient.lift v.asIdeal f hker) ?_
  intro z
  obtain ⟨y, rfl⟩ := residue_surjective z
  let U := {x : v.adicCompletion F | Valued.v (x - y.1) < 1}
  have ho : IsOpen U := by
    simpa only [Set.preimage_ofPred_eq, Pi.sub_apply, id_eq, Valuation.restrict_lt_one_iff, U] using!
      (Valued.isOpen_ball (v.adicCompletion F) 1).preimage
        (continuous_id.sub (continuous_const (y := y.1)))
  have hy : y.1 ∈ U := by simp [U]
  obtain ⟨_, hx, x, rfl⟩ := (mem_closure_iff.mp (v.denseRange_algebraMap F y.1)) U ho hy
  change Valued.v (algebraMap F (v.adicCompletion F) x - y.1) < 1 at hx
  have hi : v.valuation F x ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' x]
    have h := Valued.v.map_add_le hx.le (show Valued.v y.1 ≤ 1 from y.2)
    rw [sub_add_cancel] at h
    exact h
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hi 1
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  rw [Ideal.Quotient.lift_mk]
  change residue O (algebraMap (𝓞 F) O a) = residue O y
  rw [← sub_eq_zero, ← map_sub]
  apply hz
  have hax : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a - x)) < 1 := by
    exact lt_of_eq_of_lt (v.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 F) F a - x)) ha
  rw [map_sub] at hax
  have h := Valued.v.map_add_lt hax hx
  rw [sub_add_sub_cancel] at h
  exact h
