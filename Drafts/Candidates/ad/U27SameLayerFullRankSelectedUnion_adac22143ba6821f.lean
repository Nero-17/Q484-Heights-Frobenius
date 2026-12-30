import U27JointGridActualBothIndices
import U27ActualMarginToLarge
import U27FWSelectedSequenceExceptional

open Q484.MovingCompare Q484.Unnumbered Q484.Stopping Module Q484.Tensor Q484.Tensor.U26 Q484.Tensor.U27Large Q484.Unnumbered20 Filter Asymptotics
open scoped Classical

theorem Q484.Tensor.u27SameLayerFullRankSelectedUnion : open Q484.MovingCompare Q484.Unnumbered Q484.Stopping Module Q484.Tensor Q484.Tensor.U26 Q484.Tensor.U27Large Q484.Unnumbered20 Filter Asymptotics in open scoped Classical in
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
 ∀ (margin : ℕ → ℝ), Tendsto margin atTop atTop →
 ∀ (whole : ℕ → ℤ → Prop),
 (∀ᶠ layer in atTop, ∀ z ∈ grid layer, whole layer z →
   ∃ (N n : ℕ) (hn : NeZero N),
   letI : NeZero N := hn
   ∃ (e : Option κ ≃ (Fin 3 × Fin 3)), e none = (0,0) ∧
   ∃ (W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ)) (_v : Basis (Fin (n+1)) ℤ (lattice W))
     (T : AddSubgroup (lattice W)) (t : Basis (Fin (n+1)) ℤ T)
     (S : AddSubgroup ((Fin 3 × Fin 3) → ZMod N)) (enumS : Fintype S),
   letI : Fintype S := enumS
   S.index = m layer ∧
   ∃ (U : Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod N)) (Multiplicative S × Fin (m layer)) ℂ),
   U * sampleJets (latticePair S)
     (latticeNode (fun i : (Fin 3 × Fin 3) => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) (m layer) = 1 ∧
   ∃ (g : ((Fin 3 × Fin 3) → ZMod N) ≃+ ((Fin 3 × Fin 3) → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N)),
   (∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l)) ∧
   (let H := U25.height (m layer)
    Metric.infDist (WithLp.toLp 2 (fun i : (Fin 3 × Fin 3) => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) :
        EuclideanSpace ℂ (Fin 3 × Fin 3)) (complexSpace W : Set _) ≤ 1 / 2^(m layer)) ∧
   (let B : ℕ := Finset.univ.sup (fun j => Finset.univ.sup (fun k => ((t j).val.val k).natAbs))
    margin layer * (B : ℝ)^(n+1) ≤
      (((S.map g.toAddMonoidHom ⊔ T.map ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index) : ℝ))) →
 (∀ᶠ t in atTop, RectPass b d (m t) C ∧
    (grid t).filter (fun z => passes t z ∨ whole t z) ⊆ (grid t).filter (exceptional (m t))) ∧
 ((fun t => ((grid t).filter (fun z => passes t z ∨ whole t z)).card : ℕ → ℝ) =o[atTop] (fun t => (m t : ℝ)))) := by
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
  intro margin hmargin whole witnesses
  have both : ∀ᶠ i in atTop,
      (grid i).filter (fun z => passes i z ∨ whole i z) ⊆
        (grid i).filter (exceptional (m i)) := by
    filter_upwards [layer, sub, witnesses, u27ActualMarginToLarge margin hmargin,
      hmargin.eventually (eventually_gt_atTop ((3 : ℝ)^9))] with i hl hs hw hprice hr
    intro z hz
    obtain ⟨hz,hor⟩ := Finset.mem_filter.mp hz
    rcases hor with hpz | hwz
    · exact hs (Finset.mem_filter.mpr ⟨hz,hpz⟩)
    refine Finset.mem_filter.mpr ⟨hz,?_⟩
    by_contra hout
    obtain ⟨N,n,hn,data⟩ := hw z hz hwz
    letI : NeZero N := hn
    obtain ⟨e,he,W,v,T,t,S,enumS,rest⟩ := data
    letI : Fintype S := enumS
    obtain ⟨hS,U,hU,g,M,hg,hd,pay⟩ := rest
    let B : ℕ := Finset.univ.sup (fun j => Finset.univ.sup (fun k => ((t j).val.val k).natAbs))
    have coord (j : Fin (n+1)) (k : Fin 3 × Fin 3) : ((t j).val.val k).natAbs ≤ B :=
      (Finset.le_sup (f := fun l => ((t j).val.val l).natAbs) (Finset.mem_univ k)).trans
        (Finset.le_sup (f := fun l => Finset.univ.sup (fun q => ((t l).val.val q).natAbs))
          (Finset.mem_univ j))
    have hB : 0 < B := by
      apply Nat.pos_of_ne_zero
      intro hzero
      apply t.ne_zero 0
      apply Subtype.ext
      apply Subtype.ext
      funext k
      exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((coord 0 k).trans hzero.le))
    have bound (j : Fin (n+1)) : ‖(t j).val.val‖ ≤ (B : ℝ) := by
      apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B)).mpr
      intro k
      have h : (((t j).val.val k).natAbs : ℝ) ≤ (B : ℝ) := by exact_mod_cast coord j k
      simpa only [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs] using h
    obtain ⟨hi,lower⟩ := hprice W v T t (S.map g.toAddMonoidHom) B hB bound pay
    have upper := (hl.2 z hz hout).2 e he W v T t hB bound S hS U hU g M hg hd (margin i) hr
    exact (not_lt_of_ge lower) (upper.2.1 hi)
  refine ⟨?_,isLittleO_iff.mpr ?_⟩
  · filter_upwards [layer,both] with i hl hi
    exact ⟨hl.1,hi⟩
  · intro ε hε
    filter_upwards [both,small.def hε] with i hi he
    refine le_trans ?_ he
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast Finset.card_le_card hi
