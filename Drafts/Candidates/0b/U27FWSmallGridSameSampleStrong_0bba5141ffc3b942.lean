import U27FWSameNodeScalePass
import Q484.Unnumbered20.SmallGrid

open Q484.Tensor Q484.Stopping Q484.Unnumbered20 Filter Asymptotics Real
open scoped Classical

theorem Q484.Tensor.u27FWSmallGridSameSampleStrong : (open Q484.Tensor Q484.Stopping Q484.Unnumbered20 Filter Asymptotics Real in open scoped Classical in
(∀ {κ : Type} [Fintype κ] [DecidableEq κ]
    {grid : ℕ → Finset ℤ} {passes : ℕ → ℤ → Prop} {m : ℕ → ℕ}
    (p : ∀ i : SmallGrid grid passes, SmallNode κ (m i.val.1) i.val.2
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i.val.1) / log 2)⌋₊ - 1))
    {D : ℕ → ℝ},
    (∀ᶠ t in atTop, 1 < D t) →
    (∀ᶠ i in smallLayers grid passes,
      D i.val.1 ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) →
    ((fun i => log ((p i).B : ℝ)) =o[smallLayers grid passes] (fun i => log (D i.val.1))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ z : ℤ, ∀ hz : z ∈ grid t, ∀ hp : passes t z,
      let x := p ⟨(t,z),hz,hp⟩;
      let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1;
      ∃ (hi : 1 < D t)
        (hd : D t ≤ ((x.S.map x.g.toAddMonoidHom ⊔ x.T).index : ℝ))
        (hb : (x.B : ℝ) ≤ D t ^ ((1 : ℝ)/9))
        (q : FWSideTest κ (m t) z H),
        q = ⟨x.e,x.he,x.N,x.hn,x.S,x.hm,x.h,x.hs,x.enumS,x.hc,x.g,x.M,x.hg,
          x.n,x.B,x.a,x.lin,x.basis,x.T,x.hT,D t,hi,hd,hb,x.s,x.dist⟩ ∧
        appASamplePass κ (m t) z ∧
        (q.B : ℝ)^(q.n+1) ≤ D t ∧ D t ≤ (m t : ℝ) ∧
        (q.B : ℝ)^(q.n+1) ≤ (D t)^ε ∧ (D t)^ε ≤ (m t : ℝ)^ε ∧
        (∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
          (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (x.e i).1 (x.e i).2 -
          ∑ j, x.s j * (x.a j i : ℂ)‖ ≤ 1 / 2^((m t)^4)))) := by
  intro κ _ _ grid passes m p D hD hd hB ε hε
  have hd0 : ∀ᶠ i in smallLayers grid passes, 1 < D i.val.1 := by
    apply Filter.eventually_comap.mpr
    filter_upwards [hD] with t ht
    intro i hi
    exact hi.symm ▸ ht
  have hall := u27FWSameNodeScalePass (κ := κ) (ι := SmallGrid grid passes)
    (l := smallLayers grid passes) (m := fun i => m i.val.1)
    (z := fun i => i.val.2) (D := fun i => D i.val.1) p hd0 hd hB
  have both := hall.and (hB.bound (show 0 < ε / 9 by positivity))
  unfold smallLayers at both
  filter_upwards [Filter.eventually_comap.mp both] with t ht
  intro z hz hpass
  let i : SmallGrid grid passes := ⟨(t,z),hz,hpass⟩
  obtain ⟨⟨hi,hidx,hb,q,hq,hpass'⟩,hl⟩ := ht i rfl
  have hs : q.scale = D t := by rw [hq]
  have hqB : q.B = (p i).B := by rw [hq]
  have hpos : 0 < D t := zero_lt_one.trans hi
  have hBpos : 0 < ((p i).B : ℝ) := by
    exact_mod_cast (show 0 < (p i).B from (p i).pos)
  have hsmall : (q.B : ℝ) ≤ q.scale ^ (ε / 9) := by
    rw [hs,hqB]
    apply (Real.log_le_log_iff hBpos (Real.rpow_pos_of_pos hpos _)).mp
    rw [Real.log_rpow hpos]
    change ‖log ((p i).B : ℝ)‖ ≤ ε / 9 * ‖log (D t)‖ at hl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hi)] at hl
    exact (le_abs_self _).trans hl
  have hbase := q.power_price (δ := 1) zero_le_one q.small
  rw [Real.rpow_one,hs] at hbase
  have hlevel : D t ≤ (m t : ℝ) := hs.symm.le.trans q.scale_le_level
  have heps := q.power_price hε.le hsmall
  rw [hs] at heps
  exact ⟨hi,hidx,hb,q,hq,hpass',hbase,hlevel,heps,
    Real.rpow_le_rpow hpos.le hlevel hε.le,(p i).dist⟩
