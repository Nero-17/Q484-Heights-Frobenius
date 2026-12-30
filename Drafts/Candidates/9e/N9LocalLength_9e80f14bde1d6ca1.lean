import Mathlib

namespace Q484.Local

theorem n9LocalLength :
  ∀ {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (g : A) (_hg : g ≠ 0),
    (∀ (z : Ideal A) [z.IsPrime], g ∈ z →
      ∃ p ∈ (Ideal.span ({g} : Set A)).minimalPrimes, p ≤ z) ∧
    (∀ (p : Ideal A) [p.IsPrime],
      p ∈ (Ideal.span ({g} : Set A)).minimalPrimes →
      let O := Localization.AtPrime p
      let J := (Ideal.span ({g} : Set A)).map (algebraMap A O)
      let n := Module.length O (O ⧸ J)
      n ≠ ⊤ ∧ 0 < n.toNat ∧
      ∀ v : Oˣ, Module.length O (O ⧸ (Ideal.span ({(v : O) * algebraMap A O g} : Set O))) = n) := by
  intro A _ _ _ g _hg
  constructor
  · intro z _ hz
    exact Ideal.exists_minimalPrimes_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz))
  · intro p _ hp
    let O := Localization.AtPrime p
    let J := (Ideal.span ({g} : Set A)).map (algebraMap A O)
    have hmin : IsLocalRing.maximalIdeal O ∈ J.minimalPrimes := by
      dsimp only [J, O]
      rwa [IsLocalization.minimalPrimes_map p.primeCompl (Localization.AtPrime p)
        (Ideal.span ({g} : Set A)), Set.mem_preimage, Localization.AtPrime.under_maximalIdeal]
    have hproper : J ≠ ⊤ :=
      ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal O).ne_top hmin.1.2
    letI : Nontrivial (O ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hproper
    letI : IsArtinianRing (O ⧸ J) :=
      IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hmin
    have hfinite : Module.length O (O ⧸ J) ≠ ⊤ := by
      rw [Module.length_eq_of_surjective (R := O ⧸ J) Ideal.Quotient.mk_surjective]
      exact Module.length_ne_top
    refine ⟨hfinite, ENat.toNat_pos (ne_of_gt Module.length_pos) hfinite, ?_⟩
    intro v
    have heq : Ideal.span ({(v : O) * algebraMap A O g} : Set O) = J := by
      rw [Ideal.span_singleton_mul_left_unit v.isUnit]
      unfold J
      rw [Ideal.map_span, Set.image_singleton]
      <;> rfl
    exact congrArg (fun I : Ideal O => Module.length O (O ⧸ I)) heq

end Q484.Local
