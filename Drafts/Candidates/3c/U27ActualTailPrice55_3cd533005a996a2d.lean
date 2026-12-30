import U27JointGridActualBothIndices
import U27ActualPointwisePrice53
open Q484.MovingCompare Q484.Unnumbered Q484.Stopping Module Q484.Tensor Q484.Tensor.U26 Q484.Tensor.U27Large Filter Asymptotics
open scoped Classical

theorem Q484.Tensor.u27ActualTailPrice55 :
(∀ {p : ℕ}, p.Prime → ∀ (b : ℂ), b.im ≠ 0 → ∀ (d : ℕ),
  ∃ (m : ℕ → ℕ) (C : ℝ), 0 < C ∧ Tendsto m atTop atTop ∧
    (∀ t, (m t).Coprime p) ∧
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (grid : ℕ → Finset ℤ),
      (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
      (∀ᶠ layer in atTop, RectPass b d (m layer) C ∧
       ∀ z ∈ grid layer, ¬ exceptional (m layer) z →
        (∀ {N n B : ℕ} [NeZero N]
    (e : Option κ ≃ (Fin 3 × Fin 3)) (he : e none = (0,0))
    (W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ)) (v : Basis (Fin (n+1)) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) (t : Basis (Fin (n+1)) ℤ T)
    (hB : 0 < B) (hb : ∀ j, ‖(t j).val.val‖ ≤ (B : ℝ))
    (S : AddSubgroup ((Fin 3 × Fin 3) → ZMod N)) [Fintype S] (hm : S.index = (m layer))
    (U : Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod N)) (Multiplicative S × Fin (m layer)) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : (Fin 3 × Fin 3) => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) (m layer) = 1)
    (g : ((Fin 3 × Fin 3) → ZMod N) ≃+ ((Fin 3 × Fin 3) → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hd : let H := U25.height (m layer)
      Metric.infDist (WithLp.toLp 2 (fun i : (Fin 3 × Fin 3) => (sepZ (2*Real.pi*Complex.I) z -
        (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) :
          EuclideanSpace ℂ (Fin 3 × Fin 3)) (complexSpace W : Set _) ≤ 1 / 2^(m layer))
      (((S.map g.toAddMonoidHom ⊔ T.map
        ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index) : ℝ) ≤
        3^9 * (B : ℝ)^(n+1)))) := by
  intro p hp b hb d
  obtain ⟨m,C,hC,hm,hcop,all⟩ := u27JointGridActualBothIndices hp b hb d
  refine ⟨m,C,hC,hm,hcop,?_⟩
  intro κ _ _ D grid hg
  filter_upwards [(all κ D grid hg).2] with layer hl
  refine ⟨hl.1,?_⟩
  intro z hz hout N n B _ e he W v T t hB bound S _ hS U hU g M hg' hd
  exact u27ActualPointwisePrice53 W T t S g hB (fun r hr =>
    ((hl.2 z hz hout).2 e he W v T t hB bound S hS U hU g M hg' hd r hr).2.2.2)
