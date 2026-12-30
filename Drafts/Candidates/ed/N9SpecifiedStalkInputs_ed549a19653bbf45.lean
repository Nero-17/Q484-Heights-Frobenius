import N9SpecifiedComponentLength
import N9StalkLengthTransport

namespace Q484.Local

theorem n9SpecifiedStalkInputs : ∀ {A S : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing S]
    (g : A) (_hg : g ≠ 0),
    let I := Ideal.span ({g} : Set A)
    ∀ (D : Set ↥(PrimeSpectrum.zeroLocus (I : Set A)))
      (_hD : D ∈ irreducibleComponents ↥(PrimeSpectrum.zeroLocus (I : Set A)))
      (p : PrimeSpectrum A)
      (_hp : p.asIdeal ∈ I.minimalPrimes)
      (_himage : (Subtype.val : ↥(PrimeSpectrum.zeroLocus (I : Set A)) → PrimeSpectrum A) '' D =
        PrimeSpectrum.zeroLocus (p.asIdeal : Set A))
      (e : Localization.AtPrime p.asIdeal ≃+* S) (h : S) (v : Sˣ)
      (_htransition : h = (v : S) * e (algebraMap A (Localization.AtPrime p.asIdeal) g)),
      Ideal.span ({h} : Set S) ≠ ⊤ ∧
      Module.length S (S ⧸ Ideal.span ({h} : Set S)) ≠ ⊤ := by
  intro A S ac ad an sc g hg I D hD p hp himage e h v htransition
  obtain ⟨p₀, ⟨hp₀, himage₀, _, hlen⟩, _⟩ :=
    n9SpecifiedComponentLength g hg D hD
  have heq : p₀ = p := by
    apply PrimeSpectrum.ext
    have hr := (PrimeSpectrum.zeroLocus_eq_iff (I := p₀.asIdeal) (J := p.asIdeal)).mp
      (himage₀.symm.trans himage)
    exact hp₀.1.1.radical.symm.trans (hr.trans hp.1.1.radical)
  subst p₀
  let O := Localization.AtPrime p.asIdeal
  have he := n9StalkLengthTransport e (algebraMap A O g) h v htransition
  have hj : I.map (algebraMap A O) = Ideal.span ({algebraMap A O g} : Set O) := by
    change (Ideal.span ({g} : Set A)).map (algebraMap A O) = _
    rw [Ideal.map_span, Set.image_singleton]
  rw [← hj] at he
  have fin : Module.length S (S ⧸ Ideal.span ({h} : Set S)) ≠ ⊤ := by
    rw [← he]
    exact hlen.1
  have nz : Module.length S (S ⧸ Ideal.span ({h} : Set S)) ≠ 0 := by
    rw [← he]
    intro hz
    have pos : 0 < (Module.length O (O ⧸ I.map (algebraMap A O))).toNat := hlen.2.1
    rw [hz] at pos
    exact (Nat.lt_irrefl 0) pos
  exact ⟨Ideal.Quotient.nontrivial_iff.mp (Module.length_pos_iff.mp (pos_of_ne_zero nz)), fin⟩

end Q484.Local
