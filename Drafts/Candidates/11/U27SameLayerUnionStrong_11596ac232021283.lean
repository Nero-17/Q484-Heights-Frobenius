import U27SameLayerFullRankSelectedUnion
import U27FWSmallGridSameSampleStrong

open Q484.MovingCompare Q484.Unnumbered Q484.Stopping Module Q484.Tensor Q484.Tensor.U26 Q484.Tensor.U27Large Q484.Unnumbered20 Filter Asymptotics Real
open scoped Classical

theorem Q484.Tensor.u27SameLayerUnionStrong :
(∀ {p : ℕ}, p.Prime → ∀ (b : ℂ), b.im ≠ 0 → ∀ (d : ℕ),
 ∃ (m : ℕ → ℕ) (C : ℝ), 0 < C ∧ Tendsto m atTop atTop ∧
 (∀ t, (m t).Coprime p) ∧
 ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (r : ℕ) (grid : ℕ → Finset ℤ),
 (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^r) →
 ((fun t => ((grid t).filter (exceptional (m t))).card : ℕ → ℝ) =o[atTop] (fun t => (m t : ℝ))) ∧
 ∀ (passes : ℕ → ℤ → Prop),
 ∀ (p : ∀ i : SmallGrid grid passes, SmallNode κ (m i.val.1) i.val.2
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i.val.1) / log 2)⌋₊ - 1))
    (D : ℕ → ℝ),
    (∀ᶠ i in smallLayers grid passes, (p i).h = sepZ (2*Real.pi*Complex.I) b) →
    (∀ᶠ t in atTop, 1 < D t) →
    (∀ᶠ i in smallLayers grid passes,
      D i.val.1 ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) →
    ((fun i => log ((p i).B : ℝ)) =o[smallLayers grid passes] (fun i => log (D i.val.1))) →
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
 ((fun t => ((grid t).filter (fun z => passes t z ∨ whole t z)).card : ℕ → ℝ) =o[atTop] (fun t => (m t : ℝ))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, RectPass b d (m t) C ∧
    (grid t).filter (fun z => passes t z ∨ whole t z) ⊆ (grid t).filter (exceptional (m t)) ∧
    (∀ z : ℤ, ∀ hz : z ∈ grid t, ∀ hp : passes t z,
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
  intro prime hp b hb d
  obtain ⟨m,C,hC,hm,hcop,all⟩ := u27SameLayerFullRankSelectedUnion hp b hb d
  refine ⟨m,C,hC,hm,hcop,?_⟩
  intro κ _ _ r grid hg
  obtain ⟨small, joint⟩ := all κ r grid hg
  refine ⟨small, ?_⟩
  intro passes p D hh hD hd hB margin hmargin whole hw
  have together := joint passes (by
    intro φ hφ z hz
    let j : ℕ → SmallGrid grid passes := fun i => ⟨(φ i,z i),(hz i).1,(hz i).2.1⟩
    have hj : Tendsto j atTop (smallLayers grid passes) := by
      apply tendsto_comap_iff.mpr
      exact hφ.tendsto_atTop
    exact ⟨0,fun i => D (φ i),fun i => p (j i),hj.eventually hh,
      hφ.tendsto_atTop.eventually hD,hj.eventually hd,hB.comp_tendsto hj⟩)
    margin hmargin whole hw
  refine ⟨together.2, ?_⟩
  intro ε hε
  filter_upwards [together.1, u27FWSmallGridSameSampleStrong p hD hd hB ε hε] with t ht hstrong
  exact ⟨ht.1, ht.2, hstrong⟩
