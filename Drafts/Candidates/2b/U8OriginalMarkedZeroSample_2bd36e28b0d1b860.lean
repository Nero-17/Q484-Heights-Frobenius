import Q484.Local.DiscReceivingRows
import Q484.PositiveSection.ZeroGridSelectedAccept
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
theorem u8OriginalMarkedZeroSample : (open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.PositiveSection in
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
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c) {I : Type*}
    (P : I → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (d : ℕ) (H B : ℝ) (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) H)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N)
    (family : FullGrid (Fin n) N → F → Prop)
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (q₁ : ℕ) (accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q₁^c)
    (ha₁ : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept₁ w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (he : ∀ x z, family x z → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z),
    ∃ (t : T → Option (Fin n) → Fin n → ZMod N) (S : Finset (FullGrid (Fin n) N))
      (good : FinitePlace F → FullGrid (Fin n) N → Prop)
      (archQ arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
      (a : InfinitePlace F → ℝ) (f : FinitePlace F → ℝ),
      Function.Injective t ∧
      S = univ.image (fun i => gridTorsionEmbed (Fin n) N (t i)) ∧
      (∀ w : ↥(receivingPlaces F place), good w.val = accept₁ ((receivingIndex F place).symm w)) ∧
      (∀ w x, (S.filter fun y => ¬ accept₁ w (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ accept₁ w (discShear (b w) (x+y))).card ≤ c) ∧
      (∀ w x, arch w x ↔ archQ w (0,x.2)) ∧
      (∀ w x, (S.filter fun y => ¬ archQ w (x+y)).card ≤ c) ∧
      (∀ w x, archQ w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) ∧
      S.Nonempty ∧ S.card = Fintype.card T ∧
      (∀ v x, (S.filter fun y => ¬ good v (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) ∧
      (∀ w, 0 ≤ a w) ∧ (∀ v, 0 ≤ f v) ∧
      (∀ q, coefficientCost q f a ≤ H + (B + height * Real.log N) * d +
        Real.log (((d : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))) ∧
      (∀ w x, arch w x → ∀ z, family x z → ‖w.embedding z‖ ≤ Real.exp (a w)) ∧
      (∀ v ∉ receivingPlaces F place, ∀ x, good v x → ∀ z, family x z → v z ≤ Real.exp (f v)) ∧
      (∀ w x, arch w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ w : ↥(receivingPlaces F place), ∀ x, good w.val x → accept₁ ((receivingIndex F place).symm w) x)) := by
  intro K F _ _ _ _ _ A E n N _ base J _ C Q label place _ p _ _ g s c e₀ height Cinc H₀ G
  intro sel T _ _ _ hsize hg hTor hcg I P d H B hd hc budget family b q₁ accept₁ hq₁ ht₁ ha₁ he
  subst s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ho⟩ := zeroArchSelection sel
  obtain ⟨q,_,archQ,hq,hc₀,hi,hp,ht,_,hw,hh,_,_⟩ := sel
  obtain ⟨loci,hl,cert⟩ := ho (T := T)
  let incidence := (powersetCard (g+1) (univ : Finset T)).biUnion
    (fun S => incidenceSamples S (productLoci (loci S)))
  obtain ⟨good,count,fin⟩ := otherAcceptance C 0 label (receivingPlaces F place)
    g incidence (H₀ * (1 + Real.log N)) G B budget cert
  let valid := fun t => t ∉ incidence ∧ Function.Injective t
  let arch := fun w (x : FullGrid (Fin n) N) => archQ w ((0 : Fin N),x.2)
  have hh₀ : ∀ w x, arch w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^height := by
    intro w x hx
    rw [zeroArchHeight C Q label]
    exact hh w _ hx
  obtain ⟨a,f,ha₀,hf,cost,harch,hfin⟩ := zeroGridEval C label P d height H B hd hc
    (receivingPlaces F place) arch (fun t : Subtype valid => good t.val) hh₀
    (fun t => fin t.val t.property.1 t.property.2) family he
  let recv := receivingPlaces F place
  let ac := fun w => accept₁ ((receivingIndex F place).symm w)
  let allGood := fun t (v : FinitePlace F) x =>
    if hv : v ∈ recv then ac ⟨v,hv⟩ x else good t v x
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
    (fun t ht hinj v hv x => by
      simpa only [allGood, dif_neg hv] using count t ht hinj v hv x)
  let z : Subtype valid := ⟨t,ht₀,hi₀⟩
  have heq (w : ↥(receivingPlaces F place)) : allGood t w.val = ac w := by
    funext x
    simp only [allGood, recv, dif_pos w.property]
  have haccept (w : ↥(primesOverFinset place (𝓞 F))) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ accept₁ w (x+y)).card ≤ c := by
    simpa only [heq ((receivingIndex F place) w), ac, Equiv.symm_apply_apply] using
      hbad ((receivingIndex F place) w).val x
  refine ⟨t,S,allGood t,archQ,arch,a,f z,hi₀,himage,heq,haccept,?_,fun _ _ => Iff.rfl,
    hbad',hh,hne,hcard,hbad,?_,ha₀,hf z,cost z,harch,?_,hh₀,?_⟩
  · intro w x
    refine le_trans (Finset.card_le_card ?_) (haccept w (discShear (b w) x))
    intro y hy
    obtain ⟨hy,hn⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hy,?_⟩
    rw [himage] at hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    have hshift : discShear (b w) (x + gridTorsionEmbed (Fin n) N (t i)) =
        discShear (b w) x + gridTorsionEmbed (Fin n) N (t i) := by
      apply (discShear (b w)).symm.injective
      rw [Equiv.symm_apply_apply, discShear_translate, Equiv.symm_apply_apply]
    rw [hshift] at hn
    exact hn
  · intro w x
    refine le_trans (Finset.card_le_card ?_) (hbad' w ((0 : Fin N),x.2))
    intro y hy
    obtain ⟨hy,hn⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hy,?_⟩
    rw [himage] at hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    have hz : (((0 : Fin N),x.2) : FullGrid (Fin n) N) + gridTorsionEmbed (Fin n) N (t i) =
        ((0 : Fin N),(x + gridTorsionEmbed (Fin n) N (t i)).2) := by
      apply Prod.ext
      · change (0 : Fin N) + 0 = 0
        exact zero_add _
      · rfl
    rw [hz]
    exact hn
  · intro v hv x hx
    apply hfin z v hv x
    simpa only [allGood, recv, dif_neg hv] using hx
  · intro w x hx
    rw [heq w] at hx
    exact hx
end Q484.PositiveSection
