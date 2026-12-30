import Mathlib

open Topology TopologicalSpace PrimeSpectrum

theorem Q484.Local.n9SpecifiedComponentPrime : ∀ {A : Type} [CommRing A] (I : Ideal A)
    (D : Set ↥(PrimeSpectrum.zeroLocus (I : Set A)))
    (_hD : D ∈ irreducibleComponents ↥(PrimeSpectrum.zeroLocus (I : Set A))),
    let j : ↥(PrimeSpectrum.zeroLocus (I : Set A)) → PrimeSpectrum A := Subtype.val
    ∃! p : Ideal A, p ∈ I.minimalPrimes ∧
      j '' D = PrimeSpectrum.zeroLocus (p : Set A) ∧
      (∀ q : PrimeSpectrum A, q ∈ j '' D ↔ p ≤ q.asIdeal) := by
  intro A inst I D hD j
  let p := vanishingIdeal (j '' D)
  have emb : IsEmbedding j := IsEmbedding.subtypeVal
  have hc : IsClosed (j '' D) :=
    (isClosed_zeroLocus (I : Set A)).isClosedMap_subtype_val D
      (isClosed_of_mem_irreducibleComponents _ hD)
  have hp : p.IsPrime :=
    isIrreducible_iff_vanishingIdeal_isPrime.mp (hD.1.image j emb.continuous.continuousOn)
  have hI : I ≤ p := by
    apply (subset_zeroLocus_iff_le_vanishingIdeal (j '' D) I).mp
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have eq : j '' D = zeroLocus (p : Set A) :=
    ((zeroLocus_vanishingIdeal_eq_closure (j '' D)).trans hc.closure_eq).symm
  have points (q : PrimeSpectrum A) : q ∈ j '' D ↔ p ≤ q.asIdeal := by
    rw [eq]
    exact mem_zeroLocus q (p : Set A)
  have mi : p ∈ I.minimalPrimes := by
    refine ⟨⟨hp, hI⟩, ?_⟩
    intro r hr hrp
    let q : PrimeSpectrum A := ⟨r, hr.1⟩
    let x : ↥(zeroLocus (I : Set A)) := ⟨q, (mem_zeroLocus q _).mpr hr.2⟩
    have sub : D ⊆ closure ({x} : Set ↥(zeroLocus (I : Set A))) := by
      rw [emb.closure_eq_preimage_closure_image, Set.image_singleton,
        PrimeSpectrum.closure_singleton]
      intro z hz
      exact (mem_zeroLocus (j z) (r : Set A)).mpr
        (hrp.trans ((points (j z)).mp ⟨z, hz, rfl⟩))
    have back : closure ({x} : Set ↥(zeroLocus (I : Set A))) ⊆ D :=
      hD.2 isIrreducible_singleton.closure sub
    exact (points q).mp ⟨x, back (subset_closure (Set.mem_singleton x)), rfl⟩
  refine ⟨p, ⟨mi, eq, points⟩, ?_⟩
  rintro r ⟨hr, er, _⟩
  have he := (zeroLocus_eq_iff (I := r) (J := p)).mp (er.symm.trans eq)
  exact hr.1.1.radical.symm.trans (he.trans hp.radical)
