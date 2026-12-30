import N9SpecifiedComponentPrime
import N9LocalLength

namespace Q484.Local

theorem n9SpecifiedComponentLength : ∀ {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (g : A) (_hg : g ≠ 0),
    let I := Ideal.span ({g} : Set A)
    ∀ (D : Set ↥(PrimeSpectrum.zeroLocus (I : Set A)))
      (_hD : D ∈ irreducibleComponents ↥(PrimeSpectrum.zeroLocus (I : Set A))),
      let j : ↥(PrimeSpectrum.zeroLocus (I : Set A)) → PrimeSpectrum A := Subtype.val
      ∃! p : PrimeSpectrum A, p.asIdeal ∈ I.minimalPrimes ∧
        j '' D = PrimeSpectrum.zeroLocus (p.asIdeal : Set A) ∧
        (∀ q : PrimeSpectrum A, q ∈ j '' D ↔ p.asIdeal ≤ q.asIdeal) ∧
        (let O := Localization.AtPrime p.asIdeal
         let J := I.map (algebraMap A O)
         let n := Module.length O (O ⧸ J)
         n ≠ ⊤ ∧ 0 < n.toNat ∧
           ∀ v : Oˣ, Module.length O (O ⧸ (Ideal.span ({(v : O) * algebraMap A O g} : Set O))) = n) := by
  intro A inst domain noeth g hg I D hD j
  obtain ⟨P, ⟨hP, hImage, hPoints⟩, hUnique⟩ :=
    n9SpecifiedComponentPrime I D hD
  let p : PrimeSpectrum A := ⟨P, hP.1.1⟩
  refine ⟨p, ⟨hP, hImage, hPoints, ?_⟩, ?_⟩
  · exact @(n9LocalLength g hg).2 p.asIdeal hP.1.1 hP
  · rintro q ⟨hq, hqImage, hqPoints, _⟩
    have he : q.asIdeal = p.asIdeal :=
      hUnique q.asIdeal ⟨hq, hqImage, hqPoints⟩
    exact PrimeSpectrum.ext he

end Q484.Local
