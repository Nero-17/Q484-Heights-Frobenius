import Mathlib

open IsDedekindDomain IsLocalRing WeierstrassCurve

set_option maxHeartbeats 1600000 in
theorem Q484.Crystal.n22RationalMarkedLift :
  ∀ (F : Type*) [Field F] [NumberField F]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
  let O := ↥(v.adicCompletionIntegers F)
  ∀ (a : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField O)),
  ∃ (w : WeierstrassCurve.VariableChange O) (b : WeierstrassCurve.VariableChange F),
    w.map (IsLocalRing.residue O) = a ∧
    w.map (algebraMap O (v.adicCompletion F)) = b.map (algebraMap F (v.adicCompletion F)) ∧
    ∀ (A B : WeierstrassCurve O),
      a • (B.map (IsLocalRing.residue O)) = A.map (IsLocalRing.residue O) →
      A.map (IsLocalRing.residue O) = (w • B).map (IsLocalRing.residue O) := by
  intro F _ _ v O a
  have hz (c : ↥(v.adicCompletionIntegers F)) (hc : Valued.v (c : v.adicCompletion F) < 1) :
      residue O c = 0 := by
    rw [residue_eq_zero_iff]
    change ¬ IsUnit c
    exact fun hu => hc.ne (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu)
  have lift (z : ResidueField O) : ∃ (b : O) (x : F),
      residue O b = z ∧ algebraMap O (v.adicCompletion F) b = algebraMap F (v.adicCompletion F) x := by
    obtain ⟨y, rfl⟩ := residue_surjective z
    let U := {x : v.adicCompletion F | Valued.v (x - y.1) < 1}
    have ho : IsOpen U := by
      simpa only [Set.preimage_ofPred_eq, Pi.sub_apply, id_eq, Valuation.restrict_lt_one_iff, U] using!
        (Valued.isOpen_ball (v.adicCompletion F) 1).preimage
          (continuous_id.sub (continuous_const (y := y.1)))
    have hy : y.1 ∈ U := by simp [U]
    obtain ⟨_, hx, x, rfl⟩ := (mem_closure_iff.mp (v.denseRange_algebraMap F y.1)) U ho hy
    change Valued.v (algebraMap F (v.adicCompletion F) x - y.1) < 1 at hx
    have hi : Valued.v (algebraMap F (v.adicCompletion F) x) ≤ 1 := by
      have h := Valued.v.map_add_le hx.le (show Valued.v y.1 ≤ 1 from y.2)
      rw [sub_add_cancel] at h
      exact h
    let b : O := ⟨algebraMap F (v.adicCompletion F) x, hi⟩
    refine ⟨b, x, ?_, rfl⟩
    rw [← sub_eq_zero, ← map_sub]
    apply hz
    exact hx
  obtain ⟨u, U, hu, hU⟩ := lift (a.u : ResidueField O)
  obtain ⟨r, R, hr, hR⟩ := lift a.r
  obtain ⟨s, S, hs, hS⟩ := lift a.s
  obtain ⟨t, T, ht, hT⟩ := lift a.t
  have unit : IsUnit u := (residue_ne_zero_iff_isUnit u).mp (by rw [hu]; exact a.u.ne_zero)
  have hne : U ≠ 0 := by
    intro h
    rw [h, map_zero] at hU
    exact (unit.map (algebraMap O (v.adicCompletion F))).ne_zero hU
  let w : VariableChange O := ⟨unit.unit, r, s, t⟩
  let b : VariableChange F := ⟨Units.mk0 U hne, R, S, T⟩
  have hw : w.map (residue O) = a := by
    ext <;> simp [w, VariableChange.map, Units.coe_map, IsUnit.unit_spec, hu, hr, hs, ht]
  refine ⟨w, b, hw, ?_, ?_⟩
  · ext <;> simp [w, b, VariableChange.map, Units.coe_map, IsUnit.unit_spec, hU, hR, hS, hT]
  · intro A B hab
    rw [← WeierstrassCurve.map_variableChange, hw]
    exact hab.symm
