import Mathlib
open PrimeSpectrum
open scoped Classical
set_option maxHeartbeats 1800000 in
theorem Q484.Local.n9LocalizedQuotientComponent :
open scoped Classical in
∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (p : PrimeSpectrum A) (hp : p.asIdeal ∈ I.minimalPrimes)
    (E : Set ↥(PrimeSpectrum.zeroLocus (I : Set A)))
    (himage : (Subtype.val : ↥(PrimeSpectrum.zeroLocus (I : Set A)) → PrimeSpectrum A) '' E =
      PrimeSpectrum.zeroLocus (p.asIdeal : Set A)),
    let j := PrimeSpectrum.comap (Ideal.Quotient.mk I)
    let D := (Subtype.val : ↥(PrimeSpectrum.zeroLocus (I : Set A)) → PrimeSpectrum A) '' E
    Topology.IsClosedEmbedding j ∧
    ∃ f : A, f ∉ p.asIdeal ∧
      (∀ q ∈ I.minimalPrimes, q ≠ p.asIdeal → f ∈ q) ∧
      (Set.range j ∩ (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum A)) =
        D ∩ (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum A))) ∧
      (let u := PrimeSpectrum.comap
         (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I f)))
       Topology.IsOpenEmbedding u ∧ Topology.IsEmbedding (j ∘ u) ∧
         Set.range (j ∘ u) = D ∩ (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum A)) ∧
         p ∈ Set.range (j ∘ u)) := by
  intro A _ _ I p hp E himage j D
  have hj : Topology.IsClosedEmbedding j :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hr : Set.range j = PrimeSpectrum.zeroLocus (I : Set A) := by
    unfold j
    rw [PrimeSpectrum.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have aux : ∀ s : Finset (Ideal A), (∀ q ∈ s, q ∈ I.minimalPrimes) →
      ∃ f : A, f ∉ p.asIdeal ∧ ∀ q ∈ s, q ≠ p.asIdeal → f ∈ q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, p.isPrime.one_notMem, by simp⟩
    | @insert q s _ ih =>
      intro hs
      obtain ⟨f, hf, hfs⟩ := ih (fun r hr' => hs r (Finset.mem_insert_of_mem hr'))
      by_cases he : q = p.asIdeal
      · refine ⟨f, hf, ?_⟩
        intro r hr' hne
        rcases Finset.mem_insert.mp hr' with rfl | h
        · exact (hne he).elim
        · exact hfs _ h hne
      have hq := hs q (Finset.mem_insert_self _ _)
      have hn : ¬ q ≤ p.asIdeal := fun h => he (le_antisymm h (hp.2 hq.1 h))
      obtain ⟨b, hb, hbp⟩ := Set.not_subset.mp (show ¬ (q : Set A) ⊆ p.asIdeal from hn)
      refine ⟨b * f, fun h => (p.isPrime.mem_or_mem h).elim hbp hf, ?_⟩
      intro r hr' hne
      rcases Finset.mem_insert.mp hr' with rfl | h
      · exact Ideal.mul_mem_right _ _ hb
      · exact Ideal.mul_mem_left _ _ (hfs _ h hne)
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing A I
  obtain ⟨f, hf, hall⟩ := aux fin.toFinset (fun _ h => fin.mem_toFinset.mp h)
  have avoid : ∀ q ∈ I.minimalPrimes, q ≠ p.asIdeal → f ∈ q :=
    fun q h => hall q (fin.mem_toFinset.mpr h)
  have heq : Set.range j ∩ (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum A)) =
      D ∩ (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum A)) := by
    unfold D
    rw [hr, himage]
    ext x
    change (I ≤ x.asIdeal ∧ f ∉ x.asIdeal) ↔ (p.asIdeal ≤ x.asIdeal ∧ f ∉ x.asIdeal)
    constructor
    · rintro ⟨h, hx⟩
      obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le h
      have eq : q = p.asIdeal := by
        by_contra hn
        exact hx (hqx (avoid q hq hn))
      exact ⟨eq ▸ hqx, hx⟩
    · exact fun h => ⟨hp.1.2.trans h.1, h.2⟩
  refine ⟨hj, f, hf, avoid, heq, ?_⟩
  intro u
  have hu : Topology.IsOpenEmbedding u :=
    PrimeSpectrum.localization_away_isOpenEmbedding _ (Ideal.Quotient.mk I f)
  have him : Set.range (j ∘ u) = D ∩ (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum A)) := by
    rw [← heq, Set.range_comp]
    unfold u
    rw [PrimeSpectrum.localization_away_comap_range _ (Ideal.Quotient.mk I f)]
    change j '' (j ⁻¹' (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum A))) = _
    rw [Set.image_preimage_eq_inter_range, Set.inter_comm]
  refine ⟨hu, hj.isEmbedding.comp hu.isEmbedding, him, ?_⟩
  rw [him, ← heq, hr]
  exact ⟨hp.1.2, hf⟩
