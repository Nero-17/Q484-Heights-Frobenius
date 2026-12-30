import Q484.MixedFull.MarkedSynchronousSample
import Q484.Local.JointFiniteBudget
import Q484.Local.DiscReceivingRows
open NumberField IsDedekindDomain Finset Q484.Readout Q484.Division Q484.Local
open scoped Classical Fin.CommRing
namespace Q484.Mixed
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem u8SameSampleMarkedCounts : (open NumberField IsDedekindDomain Finset Q484.Readout Q484.Division Q484.Local Q484.Mixed in
open scoped Classical Fin.CommRing in
∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {n N : ℕ} [NeZero N] {T : Type} [Fintype T]
    (D : Type) [Fintype D] [DecidableEq D]
    (t : T → Option (Fin n) → Fin n → ZMod N)
    (S : Finset (FullGrid (Fin n) N))
    (himage : S = univ.image (fun i => gridTorsionEmbed (Fin n) N (t i)))
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (accept₁ : ↥(primesOverFinset place (𝓞 F)) → FullGrid (Fin n) N → Prop)
    (archQ : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (good : FinitePlace F → FullGrid (Fin n) N → Prop)
    (g c : ℕ) (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
    (haccept : ∀ w x, (S.filter fun y => ¬ accept₁ w (x+y)).card ≤ c)
    (harch : ∀ w x, (S.filter fun y => ¬ archQ w (x+y)).card ≤ c),
    let proj := fun (s : Bool) (y : FullGrid (Fin n) N) => if s then ((0 : Fin N),y.2) else y
    let ac := fun (s : Bool) (w : ↥(receivingPlaces F place)) (y : FullGrid (Fin n) N) =>
      let u := (receivingIndex F place).symm w
      accept₁ u (if s then y else discShear (b u) y)
    let ok := fun sv : Bool × FinitePlace F =>
      jointGood place (ac sv.1) (fun v y => good v (proj sv.1 y)) sv.2
    let both := fun sw : Bool × InfinitePlace F => fun y => archQ sw.2 (proj sw.1 y)
    let lifted := S.map (mixedHeightLift D)
    (∀ (s : Bool) v, v ∉ receivingPlaces F place → ∀ x : FullGrid (Fin n) N,
      (univ.filter fun i => ¬ good v (proj s (x + gridTorsionEmbed (Fin n) N (t i)))).card ≤
        Fintype.card (Option (Fin n)) * g) →
    (∀ s v x, (S.filter fun y => ¬ ok (s,v) (x+y)).card ≤ c) ∧
    (∀ s w x, (S.filter fun y => ¬ both (s,w) (x+y)).card ≤ c) ∧
    (∀ v x, (lifted.filter fun y => x+y ∈ markedBad (T := D) (fun s => ok (s,v))).card ≤
      (Fintype.card D+1)*c) ∧
    (∀ (w : ↥(receivingPlaces F place)) x,
      (lifted.filter fun y => x+y ∈ markedBad (T := D) (fun s => ac s w)).card ≤
        (Fintype.card D+1)*c) ∧
    (∀ w x, (lifted.filter fun y => x+y ∈ markedBad (T := D) (fun s => both (s,w))).card ≤
      (Fintype.card D+1)*c)) := by
  intro K F _ _ _ _ _ place _ n N _ T _ D _ _ t S himage b accept₁ archQ good g c hcg
  intro haccept harch proj ac ok both lifted hcount
  have hac (s : Bool) (w : ↥(receivingPlaces F place)) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ ac s w (x+y)).card ≤ c := by
    let u := (receivingIndex F place).symm w
    cases s
    · change (S.filter fun y => ¬ accept₁ u (discShear (b u) (x+y))).card ≤ c
      refine le_trans (Finset.card_le_card ?_) (haccept u (discShear (b u) x))
      intro y hy
      obtain ⟨hy,hn⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      rw [himage] at hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      have he : discShear (b u) (x + gridTorsionEmbed (Fin n) N (t i)) =
          discShear (b u) x + gridTorsionEmbed (Fin n) N (t i) := by
        apply (discShear (b u)).symm.injective
        rw [Equiv.symm_apply_apply, discShear_translate, Equiv.symm_apply_apply]
      rw [he] at hn
      exact hn
    · exact haccept u x
  have hf (s : Bool) (v : FinitePlace F) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ ok (s,v) (x+y)).card ≤ c := by
    by_cases hv : v ∈ receivingPlaces F place
    · simpa only [ok, jointGood, dif_pos hv] using hac s ⟨v,hv⟩ x
    · simp only [ok, jointGood_other place _ _ v hv]
      let emb := fun i => gridTorsionEmbed (Fin n) N (t i)
      let fail := univ.filter fun i => ¬ good v (proj s (x + emb i))
      have hb : (fail.image emb).card ≤ c :=
        Finset.card_image_le.trans ((hcount s v hv x).trans hcg)
      refine le_trans (Finset.card_le_card ?_) hb
      intro y hy
      obtain ⟨hy,hn⟩ := Finset.mem_filter.mp hy
      rw [himage] at hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩,rfl⟩
  have ha (s : Bool) (w : InfinitePlace F) (x : FullGrid (Fin n) N) :
      (S.filter fun y => ¬ both (s,w) (x+y)).card ≤ c := by
    cases s
    · exact harch w x
    · refine le_trans (Finset.card_le_card ?_) (harch w ((0 : Fin N),x.2))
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
  have liftCount (test : Bool → FullGrid (Fin n) N → Prop)
      (h : ∀ s x, (S.filter fun y => ¬ test s (x+y)).card ≤ c)
      (x : FullGrid (Fin n ⊕ D) N) :
      (lifted.filter fun y => x+y ∈ markedBad (T := D) test).card ≤ (Fintype.card D+1)*c := by
    apply markedSample test S _ x
    intro s z
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h s z
  exact ⟨hf,ha,fun v => liftCount (fun s => ok (s,v)) (fun s => hf s v),
    fun w => liftCount (fun s => ac s w) (fun s => hac s w),
    fun w => liftCount (fun s => both (s,w)) (fun s => ha s w)⟩
end Q484.Mixed
