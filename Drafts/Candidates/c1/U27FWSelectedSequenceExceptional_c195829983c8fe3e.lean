import U27JointGridActualBothIndices
import U27FWSameNodeScalePass
import Q484.Unnumbered.AppAFWPriceN6
import Q484.Unnumbered20.SmallBound

open Q484.Tensor Q484.Tensor.U26 Q484.Unnumbered20 Q484.Stopping Filter Asymptotics
open scoped Classical

theorem Q484.Tensor.u27FWSelectedSequenceExceptional : open Q484.Tensor Q484.Tensor.U26 Q484.Unnumbered20 Q484.Stopping Filter Asymptotics in open scoped Classical in
(∀ {p : ℕ}, p.Prime → ∀ (b : ℂ), b.im ≠ 0 → ∀ (d : ℕ),
 ∃ (m : ℕ → ℕ) (C : ℝ), 0 < C ∧ Tendsto m atTop atTop ∧
 (∀ t, (m t).Coprime p) ∧
 ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (r : ℕ) (grid : ℕ → Finset ℤ),
 (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^r) →
 ((fun t => ((grid t).filter (exceptional (m t))).card : ℕ → ℝ) =o[atTop] (fun t => (m t : ℝ))) ∧
 ∀ (passes : ℕ → ℤ → Prop),
 (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (z : ℕ → ℤ),
 (∀ i, z i ∈ grid (φ i) ∧ passes (φ i) (z i) ∧ ¬ exceptional (m (φ i)) (z i)) →
 ∃ (k : ℕ) (D : ℕ → ℝ)
 (x : ∀ i : ℕ, SmallNode κ (m (φ (i+k))) (z (i+k)) (U25.height (m (φ (i+k))))),
 (∀ᶠ i in atTop, (x i).h = sepZ (2*Real.pi*Complex.I) b) ∧
 (∀ᶠ i in atTop, 1 < D i) ∧
 (∀ᶠ i in atTop, D i ≤ (((x i).S.map (x i).g.toAddMonoidHom ⊔ (x i).T).index : ℝ)) ∧
 ((fun i => Real.log ((x i).B : ℝ)) =o[atTop] (fun i => Real.log (D i)))) →
 (∀ᶠ t in atTop, RectPass b d (m t) C ∧ (grid t).filter (passes t) ⊆ (grid t).filter (exceptional (m t))) ∧
 ((fun t => ((grid t).filter (passes t)).card : ℕ → ℝ) =o[atTop] (fun t => (m t : ℝ)))) := by
  intro p hp b hb d
  obtain ⟨m,C,hC,hm,hcop,all⟩ := u27JointGridActualBothIndices hp b hb d
  refine ⟨m,C,hC,hm,hcop,?_⟩
  intro κ _ _ r grid hg
  obtain ⟨small, layer⟩ := all κ r grid hg
  refine ⟨small, ?_⟩
  intro passes family
  have sub : ∀ᶠ t in atTop, (grid t).filter (passes t) ⊆
      (grid t).filter (exceptional (m t)) := by
    by_contra hn
    rw [not_eventually] at hn
    have freq : ∃ᶠ t in atTop, ∃ z ∈ grid t, passes t z ∧ ¬ exceptional (m t) z := by
      apply hn.mono
      intro t h
      by_contra hnone
      apply h
      intro z hz
      obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hz, ?_⟩
      exact Classical.byContradiction fun he => hnone ⟨z,hz,hp,he⟩
    obtain ⟨φ,hφ,bad⟩ := extraction_of_frequently_atTop freq
    choose z hz hpz hout using bad
    obtain ⟨k,D,x,hx,hD,hd,hlog⟩ := family φ hφ z (fun i => ⟨hz i,hpz i,hout i⟩)
    have ht : Tendsto (fun i : ℕ => φ (i+k)) atTop atTop :=
      hφ.tendsto_atTop.comp (tendsto_add_atTop_nat k)
    have price := u27FWSameNodeScalePass (m := fun i => m (φ (i+k)))
      (z := fun i => z (i+k)) x hD hd hlog
    obtain ⟨i,⟨hi,hiD,hbD,q,hq,_⟩,hh,hl⟩ :=
      (price.and (hx.and (ht.eventually layer))).exists
    subst q
    let y := x i
    letI : NeZero y.N := y.hn
    letI : Fintype y.S := y.enumS
    have pow : (y.B : ℝ)^(y.n+1) ≤ D i := by
      let test : FWSideTest κ (m (φ (i+k))) (z (i+k)) (U25.height (m (φ (i+k)))) :=
        ⟨y.e,y.he,y.N,y.hn,y.S,y.hm,y.h,y.hs,y.enumS,y.hc,y.g,y.M,y.hg,
          y.n,y.B,y.a,y.lin,y.basis,y.T,y.hT,D i,hi,hiD,hbD,y.s,y.dist⟩
      have h := test.power_price (δ := 1) zero_le_one hbD
      rw [Real.rpow_one] at h
      exact h
    have hi' : 1 < (y.S.map y.g.toAddMonoidHom ⊔ y.T).index := by
      exact_mod_cast hi.trans_le hiD
    have hb' : y.B^(y.n+1) ≤ (y.S.map y.g.toAddMonoidHom ⊔ y.T).index := by
      exact_mod_cast pow.trans hiD
    obtain ⟨U,hU⟩ := y.hc
    change y.h = _ at hh
    rw [hh] at hU
    exact (hl.2 _ (hz (i+k)) (hout (i+k))).1 y.e y.he y.a y.lin y.S y.T y.hT
      U hU y.g y.M y.hg hi' hb' y.hm y.basis y.s
      (fun j => (y.dist j).trans (small_error _))
  refine ⟨?_,isLittleO_iff.mpr ?_⟩
  · filter_upwards [layer,sub] with t hl hs
    exact ⟨hl.1,hs⟩
  · intro ε hε
    filter_upwards [sub,small.def hε] with t hs he
    refine le_trans ?_ he
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast Finset.card_le_card hs
