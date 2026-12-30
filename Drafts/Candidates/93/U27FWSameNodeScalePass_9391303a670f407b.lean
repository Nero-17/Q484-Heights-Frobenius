import Q484.Appendix25.ScalePass

open Q484.Tensor Q484.Unnumbered20 Filter Asymptotics Real
open scoped Classical

theorem Q484.Tensor.u27FWSameNodeScalePass : (open Q484.Tensor Q484.Unnumbered20 Filter Asymptotics Real in open scoped Classical in
(∀ {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i) / log 2)⌋₊ - 1))
    {D : ι → ℝ},
    (∀ᶠ i in l, 1 < D i) →
    (∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) →
    ((fun i => log ((p i).B : ℝ)) =o[l] (fun i => log (D i))) →
    ∀ᶠ i in l, let x := p i;
      ∃ (hi : 1 < D i)
        (hd : D i ≤ ((x.S.map x.g.toAddMonoidHom ⊔ x.T).index : ℝ))
        (hb : (x.B : ℝ) ≤ D i ^ ((1 : ℝ)/9))
        (q : FWSideTest κ (m i) (z i)
          ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i) / log 2)⌋₊ - 1)),
        q = ⟨x.e,x.he,x.N,x.hn,x.S,x.hm,x.h,x.hs,x.enumS,x.hc,x.g,x.M,x.hg,
          x.n,x.B,x.a,x.lin,x.basis,x.T,x.hT,D i,hi,hd,hb,x.s,x.dist⟩ ∧
        appASamplePass κ (m i) (z i))) := by
  intro κ _ _ ι l m z p D hD hd hB
  filter_upwards [hD, hd, fwScaleNext (H := fun i =>
    (2 : ℤ)^⌊(19/20 : ℝ) * (log (m i) / log 2)⌋₊ - 1) p hD hd hB] with i hi hidx h
  let x := p i
  let q : FWSideTest κ (m i) (z i)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i) / log 2)⌋₊ - 1) :=
    ⟨x.e,x.he,x.N,x.hn,x.S,x.hm,x.h,x.hs,x.enumS,x.hc,x.g,x.M,x.hg,
      x.n,x.B,x.a,x.lin,x.basis,x.T,x.hT,D i,hi,hidx,h.1,x.s,x.dist⟩
  exact ⟨hi,hidx,h.1,q,rfl,Or.inr (Or.inr (Or.inl ⟨q⟩))⟩
