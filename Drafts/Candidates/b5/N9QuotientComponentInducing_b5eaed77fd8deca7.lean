import Mathlib

theorem Q484.Local.n9QuotientComponentInducing :
∀ {U V : Type} [CommRing U] [CommRing V] {Y : Type} [TopologicalSpace Y]
    (J : Ideal U) (e : (U ⧸ J) ≃+* V)
    (g : PrimeSpectrum V → Y) (hg : Topology.IsEmbedding g)
    (D : Set Y) (hD : Set.range g ⊆ D) (p : Y) (hp : p ∈ Set.range g),
    J ≠ ⊤ ∧
    ∃ ι : PrimeSpectrum (U ⧸ J) → ↥D,
      Topology.IsInducing ι ∧
      (∀ q : PrimeSpectrum V, (ι (PrimeSpectrum.comap e.toRingHom q)).val = g q) ∧
      ∃ q : PrimeSpectrum V, g q = p ∧ (ι (PrimeSpectrum.comap e.toRingHom q)).val = p := by
  intro U V _ _ Y _ J e g hg D hD p hp
  obtain ⟨q, hq⟩ := hp
  constructor
  · intro htop
    have hzero : Ideal.Quotient.mk J (1 : U) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [htop]; trivial)
    have heq : (1 : V) = 0 := by
      simpa only [map_one, map_zero] using congrArg e hzero
    exact (Ideal.one_notMem q.asIdeal) (heq.symm ▸ q.asIdeal.zero_mem)
  · let H := PrimeSpectrum.homeomorphOfRingEquiv e
    have hmem : ∀ x, (g ∘ H) x ∈ D := fun x => hD ⟨H x, rfl⟩
    refine ⟨Set.codRestrict (g ∘ H) D hmem,
      (hg.isInducing.comp H.isInducing).codRestrict hmem, ?_, ?_⟩
    · intro y
      change g (H (H.symm y)) = g y
      rw [H.apply_symm_apply]
    · refine ⟨q, hq, ?_⟩
      change g (H (H.symm q)) = p
      rw [H.apply_symm_apply, hq]
