import Mathlib
import N9LocalizedQuotientComponent
import N9PrincipalQuotientAwaySquare
import N9QuotientComponentInducing
import N9FullHeightSectionPoint
import N9SmallChartDimensionLower
import N9CutComponentImage
open Q484.Local
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem Q484.Local.n9SpecifiedSliceDimension :
∀ (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] {Y : Type} [TopologicalSpace Y]
    (R H : Set Y) (hR : IsClosed R) (hH : IsClosed H)
    (C : Set ↥(R ∩ H : Set Y)) (hC : C ∈ irreducibleComponents ↥(R ∩ H : Set Y))
    (χ : PrimeSpectrum A → Y) (hχ : Topology.IsEmbedding χ)
    (r : A) (p : PrimeSpectrum A) (d : ℕ),
    let I := Ideal.span ({r} : Set A)
    let D := (Subtype.val : ↥(R ∩ H : Set Y) → Y) '' C
    let E : Set ↥(PrimeSpectrum.zeroLocus (I : Set A)) := {q | χ q.val ∈ D}
    ∀ (hp : p.asIdeal ∈ I.minimalPrimes)
      (himage : (Subtype.val : ↥(PrimeSpectrum.zeroLocus (I : Set A)) → PrimeSpectrum A) '' E =
        PrimeSpectrum.zeroLocus (p.asIdeal : Set A))
      (hdim : ∀ f : A, f ∉ p.asIdeal →
        (d : WithBot ENat) + 1 ≤ ringKrullDim (Localization.Away f)),
      (d : WithBot ENat) ≤ topologicalKrullDim C := by
  intro K A _ _ _ _ _ Y _ R H hR hH C hC χ hχ r p d I D E hp himage hdim
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨f, hf, _, _, _, hg, hrange, hp'⟩ :=
    (n9LocalizedQuotientComponent I p hp E himage).2
  let U := Localization.Away f
  let J := Ideal.span ({algebraMap A U r} : Set U)
  let g := PrimeSpectrum.comap (Ideal.Quotient.mk I) ∘
    PrimeSpectrum.comap (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I f)))
  have hD : Set.range (χ ∘ g) ⊆ D := by
    rintro _ ⟨q, rfl⟩
    have hq : g q ∈ Set.range g := ⟨q, rfl⟩
    rw [show Set.range g = _ from hrange] at hq
    obtain ⟨z, hz, he⟩ := hq.1
    change χ (g q) ∈ D
    rw [← he]
    exact hz
  obtain ⟨e, _, _⟩ := n9PrincipalQuotientAwaySquare r f
  have hmem : χ p ∈ Set.range (χ ∘ g) := by
    obtain ⟨q, hq⟩ := hp'
    exact ⟨q, congrArg χ hq⟩
  obtain ⟨hJ, ι, hι, _⟩ :=
    n9QuotientComponentInducing J e (χ ∘ g) (hχ.comp hg) D hD (χ p) hmem
  have hf0 : f ≠ 0 := fun h => hf (h.symm ▸ p.asIdeal.zero_mem)
  letI : IsDomain U := Localization.Away.isDomain hf0
  letI : Algebra.FiniteType K U := Algebra.FiniteType.trans (R := K) (S := A) (A := U) inferInstance inferInstance
  letI : IsNoetherianRing U := Algebra.FiniteType.isNoetherianRing K U
  obtain ⟨m, hm, hr, ht⟩ := n9FullHeightSectionPoint K U (algebraMap A U r) hJ
  letI : m.IsPrime := hm.isPrime
  have hl := n9SmallChartDimensionLower d (algebraMap A U r) m hr ((hdim f hf).trans ht) ι hι
  exact hl.trans_eq (n9CutComponentImage R H hR hH C hC).2.2.2.1
