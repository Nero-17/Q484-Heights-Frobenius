import Q484.PositiveSection.ZeroGridSelectedAccept
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

theorem u8OriginalSampleIncidenceCertificate : (open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.PositiveSection in
open scoped CategoryTheory.MonObj Classical Fin.CommRing in
∀ {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H₀ G : ℝ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H₀ G)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (hsize : Fintype.card T = s) (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
    (q₁ : ℕ) (accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q₁^c)
    (ha₁ : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept₁ w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N)),
    ∃ (loci : ∀ S : Finset T, Option (Fin n) → Finset (↥S → Fin n → ZMod N))
      (t : T → Option (Fin n) → Fin n → ZMod N) (S : Finset (FullGrid (Fin n) N))
      (archQ : InfinitePlace F → FullGrid (Fin n) N → Prop),
      t ∉ (powersetCard (g+1) (univ : Finset T)).biUnion
        (fun D => incidenceSamples D (productLoci (loci D))) ∧
      Function.Injective t ∧ S = univ.image (fun i => gridTorsionEmbed (Fin n) N (t i)) ∧
      S.Nonempty ∧ S.card = Fintype.card T ∧
      (∀ w x, (S.filter fun y => ¬ accept₁ w (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ archQ w (x+y)).card ≤ c) ∧
      (∀ w x, archQ w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) ∧
      ∀ f ∉ (powersetCard (g+1) (univ : Finset T)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S))), Function.Injective f →
      ∃ (base : FinitePlace F → ℝ) (cost : FinitePlace F → Option (Fin n) → Finset T → ℝ),
        (∀ v, 0 ≤ base v) ∧ (∀ q, coefficientCost q base (fun _ => 0) ≤
          H₀ * (1 + Real.log N)) ∧
        (∀ v j (S : Finset T), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset T), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ v ∈ q, cost v j S / Module.finrank ℚ F ≤ G) ∧
        ∀ v ∉ receivingPlaces F place, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset T),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C Q label y) t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (base v + cost v j S)) := by
  intro K F _ _ _ _ _ A E n N _ base J _ C Q label place _ p _ _ g s c e₀ height Cinc H₀ G
  intro sel T _ _ _ hsize hg hTor hcg q₁ accept₁ hq₁ ht₁ ha₁
  subst s
  obtain ⟨q,_,archQ,hq,hc₀,hi,hp,ht,_,hw,hh,_,ho⟩ := sel
  obtain ⟨loci,hl,cert⟩ := ho (T := T)
  let recv := receivingPlaces F place
  let ac := fun w => accept₁ ((receivingIndex F place).symm w)
  let allGood := fun (_ : T → Option (Fin n) → Fin n → ZMod N) (v : FinitePlace F)
      (x : FullGrid (Fin n) N) => if hv : v ∈ recv then ac ⟨v,hv⟩ x else True
  have hs := placeSelection (NeZero.pos N) hg hTor (gridTorsionEmbed (Fin n) N)
    loci hl recv c (min q q₁) (lt_min hq hq₁) hc₀ hcg hi hp
    (by
      rcases le_total q q₁ with h | h
      · rw [min_eq_left h]
        exact ht
      · rw [min_eq_right h]
        exact ht₁)
    ac archQ allGood
    (fun w x => (Nat.mul_le_mul_left _ (min_le_right q q₁)).trans
      (ha₁ ((receivingIndex F place).symm w) x))
    (fun w x => (Nat.mul_le_mul_left _ (min_le_left q q₁)).trans (hw w x))
  obtain ⟨t,S,ht₀,hi₀,himage,hne,hcard,hbad,hbad'⟩ := hs
    (fun _ _ _ w x hx => by simpa only [allGood, dif_pos w.property] using hx)
    (fun _ _ _ v hv x => by simp [allGood, hv])
  refine ⟨loci,t,S,archQ,ht₀,hi₀,himage,hne,hcard,?_,hbad',hh,cert⟩
  have heq (w : ↥(receivingPlaces F place)) : allGood t w.val = ac w := by
    funext x
    simp only [allGood, recv, dif_pos w.property]
  intro w x
  simpa only [heq ((receivingIndex F place) w), ac, Equiv.symm_apply_apply] using
    hbad ((receivingIndex F place) w).val x
end Q484.PositiveSection
