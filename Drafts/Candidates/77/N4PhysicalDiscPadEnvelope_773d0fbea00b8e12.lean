import Q484.MixedFull.MixedFamilyEval

open Q484.Mixed Q484.Local Q484.PositiveSection
open scoped Classical
theorem Q484.Mixed.n4PhysicalDiscPadEnvelope :
open Q484.Mixed Q484.Local Q484.PositiveSection NumberField in
open scoped Classical in
∀ {S F I : Type} [Field F] [NumberField F] [DecidableEq I] {n d J : ℕ}
  (a : S → I → (Fin d → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
  (bad' : InfinitePlace F → Finset I) (cut : ℕ) (height bound : ℝ),
  let D := 2 * (cut + J) + cut
  0 ≤ bound →
  jointEnvelope (K := F) (fun z => ∃ u i k, (∑ j, k j) < J ∧ ∃ m, (a u i k).coeff m = z) height →
  (∀ u i k, (∑ j, k j) < J → (a u i k).totalDegree ≤ D) →
  (∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) < J → ∀ m,
    ‖l.embedding ((a u i k).coeff m)‖ ≤ bound) →
  let padded := fun u i (k : Fin d → ℕ) => if (∑ j, k j) < J then a u i k else 0
  (∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, (zeroSpecialize (padded u i k)).coeff m = z)
    (height + Real.log (((D:ℝ)+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n))))) ∧
  (∀ u i k, (∑ j, k j) ≤ J → (padded u i k).totalDegree ≤ D) ∧
  (∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
    ‖l.embedding ((padded u i k).coeff m)‖ ≤ bound) := by
  intro S F I _ _ _ n d J a bad' cut height bound D hb hh hd ha padded
  let jet := fun t : S × I × (Fin d → ℕ) => padded t.1 t.2.1 t.2.2
  have hdeg : ∀ t, (jet t).totalDegree ≤ D := by
    rintro ⟨u,i,k⟩
    by_cases hk : (∑ j, k j) < J
    · simpa only [jet, padded, if_pos hk] using hd u i k hk
    · simp [jet, padded, hk]
  have hj : jointEnvelope (K := F) (fun z => ∃ t m, (jet t).coeff m = z) height := by
    apply jointWithZero hh
    rintro _ ⟨⟨u,i,k⟩,m,rfl⟩
    by_cases hk : (∑ j, k j) < J
    · exact Or.inr ⟨u,i,k,hk,m,by simp [jet, padded, hk]⟩
    · exact Or.inl (by simp [jet, padded, hk])
  refine ⟨?_, fun u i k _ => hdeg (u,i,k), ?_⟩
  · intro i
    apply jointWithZero (mixedSpecializeEnvelope jet hdeg hj)
    rintro _ ⟨u,k,_,m,rfl⟩
    exact Or.inr ⟨(u,i,k),m,rfl⟩
  · intro l u i hi k _ m
    by_cases hk : (∑ j, k j) < J
    · simpa only [padded, if_pos hk] using ha l u i hi k hk m
    · simpa [padded, hk] using hb
