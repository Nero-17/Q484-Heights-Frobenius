import Mathlib
set_option maxHeartbeats 1800000 in
theorem Q484.Local.n9PrincipalQuotientAwaySquare :
∀ {A : Type} [CommRing A] (r f : A),
    let I := Ideal.span ({r} : Set A)
    let U := Localization.Away f
    let J := Ideal.span ({algebraMap A U r} : Set U)
    let V := Localization.Away (Ideal.Quotient.mk I f)
    ∃ e : (U ⧸ J) ≃+* V,
      (∀ a : A, e (Ideal.Quotient.mk J (algebraMap A U a)) =
        algebraMap (A ⧸ I) V (Ideal.Quotient.mk I a)) ∧
      ∀ q : PrimeSpectrum V,
        PrimeSpectrum.comap (algebraMap A U)
          (PrimeSpectrum.comap (Ideal.Quotient.mk J) (PrimeSpectrum.comap e.toRingHom q)) =
        PrimeSpectrum.comap (Ideal.Quotient.mk I)
          (PrimeSpectrum.comap (algebraMap (A ⧸ I) V) q) := by
  intro A _ r f I U J V
  let g := Ideal.Quotient.mk I
  let F : U →+* V := IsLocalization.Away.map U V g f
  have sur : Function.Surjective F := by
    apply (IsLocalization.Away.map_surjective_iff U V g f).2
    intro a
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨b, 0, by simpa [g] using hb⟩
  have ker : RingHom.ker F = J := by
    have h := IsLocalization.ker_map (S := U) V g (Submonoid.map_powers g f)
    change RingHom.ker F = (RingHom.ker g).map (algebraMap A U) at h
    rw [h]
    unfold g
    rw [Ideal.mk_ker]
    unfold I J
    rw [Ideal.map_span, Set.image_singleton]
  let e := (Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective sur)
  have he : ∀ a : A, e (Ideal.Quotient.mk J (algebraMap A U a)) =
      algebraMap (A ⧸ I) V (Ideal.Quotient.mk I a) := by
    intro a
    change F (algebraMap A U a) = _
    unfold F IsLocalization.Away.map
    rw [IsLocalization.map_eq]
    rfl
  refine ⟨e, he, ?_⟩
  intro q
  apply PrimeSpectrum.ext
  ext a
  change e (Ideal.Quotient.mk J (algebraMap A U a)) ∈ q.asIdeal ↔
    algebraMap (A ⧸ I) V (Ideal.Quotient.mk I a) ∈ q.asIdeal
  rw [he]
