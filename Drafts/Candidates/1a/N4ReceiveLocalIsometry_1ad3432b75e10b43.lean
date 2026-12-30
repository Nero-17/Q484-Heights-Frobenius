import Q484.Division.Receive

open NumberField IsDedekindDomain Q484.Division

theorem Q484.Division.n4ReceiveLocalIsometry :
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (p : ℕ) [hp : Fact p.Prime]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
  [w.asIdeal.IsMaximal] [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
  (hw : (p : NumberField.RingOfIntegers F) ∈ w.asIdeal)
  (v : ↥(IsDedekindDomain.primesOverFinset w.asIdeal (NumberField.RingOfIntegers K))),
  let a := Q484.Division.pNorm p w hp.out hw
  let b := Q484.Division.receiveAbs K p w.asIdeal v
  (∀ x : F, b (algebraMap F K x) = a x) ∧
  ∃ ι : Q484.Division.ValuedCompletion a →+* Q484.Division.ValuedCompletion b,
    Isometry ι ∧ ∀ x : F, ι (algebraMap F (Q484.Division.ValuedCompletion a) x) =
      algebraMap K (Q484.Division.ValuedCompletion b) (algebraMap F K x) := by
  intro F K _ _ _ _ _ p hp w _ _ hw v a b
  let q := vPrime (NeZero.ne w.asIdeal) v
  haveI : q.asIdeal.LiesOver w.asIdeal := placeAbove_liesOver (NeZero.ne w.asIdeal) v
  let n := q.asIdeal.ramificationIdx (𝓞 F) * q.asIdeal.inertiaDeg (𝓞 F)
  have hn : 0 < n := mul_pos (q.asIdeal.ramificationIdx_pos (𝓞 F))
    (q.asIdeal.inertiaDeg_pos (𝓞 F))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hres (x : F) : FinitePlace.mk q (algebraMap F K x) = FinitePlace.mk w x ^ n :=
    FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w q x
  have hprime : FinitePlace.mk q (p : K) = FinitePlace.mk w (p : F) ^ n := by
    simpa only [map_natCast] using hres (p : F)
  have he (x : F) : b (algebraMap F K x) = a x := by
    change FinitePlace.mk q (algebraMap F K x) ^
      (-Real.log p / Real.log (FinitePlace.mk q (p : K))) =
      FinitePlace.mk w x ^ (-Real.log p / Real.log (FinitePlace.mk w (p : F)))
    have hx : 0 ≤ FinitePlace.mk w x := (FinitePlace.mk w).val.nonneg x
    rw [hres, hprime, Real.log_pow, ← Real.rpow_natCast_mul hx n,
      ← mul_div_assoc, mul_div_mul_left _ _ hn']
  have hmap : Isometry (WithAbs.map a b (algebraMap F K)) := by
    rw [AddMonoidHomClass.isometry_iff_norm]
    intro x
    exact he ((WithAbs.equiv a) x)
  refine ⟨he, UniformSpace.Completion.mapRingHom _ hmap.continuous,
    UniformSpace.Completion.isometry_mapRingHom hmap, ?_⟩
  intro x
  exact UniformSpace.Completion.mapRingHom_coe hmap.continuous ((WithAbs.equiv a).symm x)
