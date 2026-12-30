import Q484.PositiveSection.ZeroReceiveRows
import Q484.MixedFull.PolyFiniteRate

open NumberField Q484.Local Q484.Division Finset
open scoped NumberField Classical
set_option maxHeartbeats 3200000
theorem Q484.PositiveSection.n4PhysicalDiscTranslatedBad :
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Division Q484.PositiveSection Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth MvPolynomial Q484.Local Q484.Main Q484.TangentBase in
open scoped CategoryTheory.MonObj Classical NumberField in
∀ {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))

    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (H : ℝ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (sample : Finset (FullGrid (Fin n) N)) (c : ℕ)
    (good : FinitePlace F → FullGrid (Fin n) N → Prop)
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (accept : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop),
    (∀ v (x : FullGrid (Fin n) N), (sample.filter fun y => ¬ good v (x+y)).card ≤ c) →
    (∀ w (x : FullGrid (Fin n) N), (sample.filter fun y => ¬ arch w (x+y)).card ≤ c) →
    (∀ w : ↥(receivingPlaces F place), ∀ x, good w.val x → accept ((receivingIndex F place).symm w) x) →
    (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord H
      (receivingPoints E (σ w) (gridBlock 0 label y j))) →
    ∃ (bad : FinitePlace F → Finset (FullGrid (Fin n) N))
      (bad' : InfinitePlace F → Finset (FullGrid (Fin n) N)),
      (∀ v (x : FullGrid (Fin n) N), (sample.filter fun y => x+y ∈ bad v).card ≤ c) ∧
      (∀ w (x : FullGrid (Fin n) N), (sample.filter fun y => x+y ∈ bad' w).card ≤ c) ∧
      (∀ w : ↥(receivingPlaces F place), ∀ x, x ∉ bad w.val ↔ accept ((receivingIndex F place).symm w) x) ∧
      (∀ v ∉ receivingPlaces F place, ∀ x, x ∉ bad v ↔ good v x) ∧
      (∀ w x, x ∉ bad' w ↔ arch w x) ∧
      ∀ (w : ↥(receivingPlaces F place)) x, x ∉ bad w.val → ∀ j, rowBound E C.U C.coord H
        (receivingPoints E (σ ((receivingIndex F place).symm w)) (gridBlock 0 label x j)) := by
  intro K F L _ _ _ _ _ _ _ _ _ p _ place _ _ σ V E ρ _ n N _ base C H label sample c good arch accept hf ha hg ry
  let ok := fun (v : FinitePlace F) (x : Q484.Readout.FullGrid (Fin n) N) =>
    if hv : v ∈ receivingPlaces F place then accept ((receivingIndex F place).symm ⟨v,hv⟩) x else good v x
  let bad := fun v => Finset.univ.filter fun x => ¬ ok v x
  let bad' := fun w => Finset.univ.filter fun x => ¬ arch w x
  have recv (w : ↥(receivingPlaces F place)) (x : Q484.Readout.FullGrid (Fin n) N) :
      x ∉ bad w.val ↔ accept ((receivingIndex F place).symm w) x := by
    simp [bad, ok, w.property]
  refine ⟨bad,bad',?_,?_,recv,?_,?_,?_⟩
  · intro v x
    refine le_trans (Finset.card_le_card ?_) (hf v x)
    intro y hy
    obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hmem,fun hgood => (Finset.mem_filter.mp hbad).2 ?_⟩
    by_cases hv : v ∈ receivingPlaces F place
    · simp only [ok, hv, ↓reduceDIte]
      exact hg ⟨v,hv⟩ (x+y) hgood
    · simp only [ok, hv, ↓reduceDIte]
      exact hgood
  · intro w x
    simpa [bad'] using ha w x
  · intro v hv x
    simp [bad,ok,hv]
  · intro w x
    simp [bad']
  · intro w x hx
    exact ry _ x ((recv w x).mp hx)
