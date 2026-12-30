import Q484.MixedFull.MarkedSynchronousSample
import Q484.Local.JointFiniteBudget
import Q484.Local.DiscReceivingRows
import Q484.PositiveSection.ZeroArch
import Q484.Scales.PaperDefs
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset Q484.Readout Q484.Division Q484.Local Q484.Geometry Q484.PositiveSection Q484.Scales
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem u8SameSampleRegularCounts : (open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset Q484.Readout Q484.Division Q484.Local Q484.Geometry Q484.PositiveSection Q484.Scales Q484.Mixed in
open scoped CategoryTheory.MonObj Classical Fin.CommRing in
∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {V : AbelianVariety K} {E : VectorExtension V} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    {P : Type} [Fintype P] (T : Type) [Fintype T] [DecidableEq T]
    (t : P → Option (Fin n) → Fin n → ZMod N)
    (S : Finset (FullGrid (Fin n) N))
    (himage : S = univ.image (fun i => gridTorsionEmbed (Fin n) N (t i)))
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (archQ : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (good : FinitePlace F → FullGrid (Fin n) N → Prop)
    (g c₀ c m height : ℕ) (hcg : Fintype.card (Option (Fin n)) * g ≤ 2*c₀)
    (hcount : (Fintype.card T+1)*(2*c₀) ≤ c)
    (haccept : ∀ w (x : FullGrid (Fin n) N), (S.filter fun y => ¬ accept₁ w (x+y)).card ≤ 2*c₀)
    (harch : ∀ w (x : FullGrid (Fin n) N), (S.filter fun y => ¬ archQ w (x+y)).card ≤ 2*c₀)
    (hh : ∀ w (x : FullGrid (Fin n) N), archQ w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height)
    (hB : (N:ℝ)^height ≤ Real.exp (smoothR m^2)),
    let proj := fun (s : Bool) (y : FullGrid (Fin n) N) => if s then ((0 : Fin N),y.2) else y
    let ac := fun (s : Bool) (w : ↥(receivingPlaces F place)) (y : FullGrid (Fin n) N) =>
      let u := (receivingIndex F place).symm w
      accept₁ u (if s then y else discShear (b u) y)
    let ok := fun sv : Bool × FinitePlace F =>
      jointGood place (ac sv.1) (fun v y => good v (proj sv.1 y)) sv.2
    let both := fun sw : Bool × InfinitePlace F => fun y => archQ sw.2 (proj sw.1 y)
    let lifted := S.map (mixedHeightLift T)
    (∀ (s : Bool) v, v ∉ receivingPlaces F place → ∀ x : FullGrid (Fin n) N,
      (univ.filter fun i => ¬ good v (proj s (x + gridTorsionEmbed (Fin n) N (t i)))).card ≤
        Fintype.card (Option (Fin n)) * g) →
    (∀ (w : InfinitePlace F) (s : Bool) (z : FullGrid (Fin n) N), both (s,w) z →
      rowHeight C (if s then 0 else Q) label z w.embedding ≤ Real.exp (smoothR m^2)) ∧
    (∀ s v (x : FullGrid (Fin n) N), (S.filter fun y => ¬ ok (s,v) (x+y)).card ≤ 2*c₀) ∧
    (∀ s w (x : FullGrid (Fin n) N), (S.filter fun y => ¬ both (s,w) (x+y)).card ≤ 2*c₀) ∧
    (∀ (v : FinitePlace F) (x : FullGrid (Fin n ⊕ T) N), (lifted.filter fun y => x+y ∈ markedBad (T := T) (fun s => ok (s,v))).card ≤ c) ∧
    (∀ (w : ↥(receivingPlaces F place)) (x : FullGrid (Fin n ⊕ T) N),
      (lifted.filter fun y => x+y ∈ markedBad (T := T) (fun s => ac s w)).card ≤ c) ∧
    (∀ (w : InfinitePlace F) (x : FullGrid (Fin n ⊕ T) N), (lifted.filter fun y => x+y ∈ markedBad (T := T) (fun s => both (s,w))).card ≤ c)) := by
  intro K F fk nk ff nf alg place hp V E n N nz base ρ fr C Q label P fp T ft dt t S himage b accept₁ archQ good g c₀ c m height hcg hcount haccept harch hh hB
  intro proj ac ok both lifted hother
  have ha (s : Bool) (w : ↥(receivingPlaces F place)) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ ac s w (x+y)).card ≤ 2*c₀ := by
    let u := (receivingIndex F place).symm w
    cases s
    · refine le_trans (card_le_card ?_) (haccept u (discShear (b u) x))
      intro y hy
      obtain ⟨hy,hn⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hy, fun h => hn ?_⟩
      rw [himage] at hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      change accept₁ u (discShear (b u) (x + gridTorsionEmbed (Fin n) N (t i)))
      have e := discShear_translate (b u) (discShear (b u) x) (t i)
      rw [Equiv.symm_apply_apply] at e
      rw [← e, Equiv.apply_symm_apply]
      exact h
    · exact haccept u x
  have hf (s : Bool) (v : FinitePlace F) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ ok (s,v) (x+y)).card ≤ 2*c₀ := by
    by_cases hv : v ∈ receivingPlaces F place
    · refine le_trans (card_le_card ?_) (ha s ⟨v,hv⟩ x)
      intro y hy
      obtain ⟨hy,hn⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,fun h => hn ((jointGood_accept place (ac s)
        (fun l z => good l (proj s z)) ⟨v,hv⟩ (x+y)).mpr h)⟩
    · let emb := fun i => gridTorsionEmbed (Fin n) N (t i)
      let bad := univ.filter fun i => ¬ good v (proj s (x + emb i))
      refine le_trans (b := (bad.image emb).card) (card_le_card ?_)
        (card_image_le.trans ((hother s v hv x).trans hcg))
      intro y hy
      obtain ⟨hy,hn⟩ := mem_filter.mp hy
      rw [himage] at hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,fun h => hn ?_⟩,rfl⟩
      change jointGood place (ac s) (fun l z => good l (proj s z)) v (x + emb i)
      rw [jointGood_other place _ _ v hv]
      exact h
  have hw (s : Bool) (w : InfinitePlace F) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ both (s,w) (x+y)).card ≤ 2*c₀ := by
    cases s
    · exact harch w x
    · refine le_trans (card_le_card ?_) (harch w ((0 : Fin N),x.2))
      intro y hy
      obtain ⟨hy,hn⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hy,fun h => hn ?_⟩
      rw [himage] at hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      change archQ w ((0 : Fin N),x.2 + (gridTorsionEmbed (Fin n) N (t i)).2)
      change archQ w ((0 : Fin N) + 0,x.2 + (gridTorsionEmbed (Fin n) N (t i)).2) at h
      rw [add_zero] at h
      exact h
  have transfer (test : Bool → FullGrid (Fin n) N → Prop)
      (h : ∀ s (x : FullGrid (Fin n) N), (S.filter fun y => ¬ test s (x+y)).card ≤ 2*c₀)
      (x : FullGrid (Fin n ⊕ T) N) :
      (lifted.filter fun y => x+y ∈ markedBad (T := T) test).card ≤ c := by
    refine le_trans (markedSample (T := T) test S (c := 2*c₀) ?_ x) hcount
    intro s z
    simpa only [mem_filter,mem_univ,true_and] using h s z
  refine ⟨?_,hf,hw,fun v => transfer _ (fun s => hf s v),
    fun w => transfer _ (fun s => ha s w),fun w => transfer _ (fun s => hw s w)⟩
  intro w s z h
  cases s
  · exact (hh w z h).trans hB
  · change rowHeight C 0 label z w.embedding ≤ _
    rw [zeroArchHeight C Q label]
    exact (hh w (0,z.2) h).trans hB

end Q484.Mixed
