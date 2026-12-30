import U27JointGridExceptional
import U27ActualBothIndices

namespace Q484.Tensor
open Q484.MovingCompare Q484.Unnumbered Q484.Stopping Module U26 U27Large Filter Asymptotics
open scoped Classical

theorem u27JointGridActualBothIndices :
(∀ {p : ℕ}, p.Prime → ∀ (b : ℂ), b.im ≠ 0 → ∀ (d : ℕ),
  ∃ (m : ℕ → ℕ) (C : ℝ), 0 < C ∧ Tendsto m atTop atTop ∧
    (∀ t, (m t).Coprime p) ∧
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (grid : ℕ → Finset ℤ),
      (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
      ((fun t => ((grid t).filter (exceptional (m t))).card : ℕ → ℝ)
        =o[atTop] (fun t => (m t : ℝ))) ∧
      (∀ᶠ layer in atTop, RectPass b d (m layer) C ∧
       ∀ z ∈ grid layer, ¬ exceptional (m layer) z →
        NoEqual κ b (m layer) z ∧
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
    (r : ℝ) (hr : 3^9 < r),
    let J := (lattice W).toAddSubgroup.map (reduceIntegral N)
    let G := AddSubgroup.closure (Set.range fun j => reduceIntegral N (t j).val.val)
    let D := (S.map g.toAddMonoidHom ⊔ J).index
    let D' := (S.map g.toAddMonoidHom ⊔ G).index
    D' ≤ (m layer) ∧ (1 < D → D' < B^(n+1)) ∧
      (D = 1 → D' ≤ T.index ∧ (D' : ℝ) / (B : ℝ)^(n+1) ≤ 3^9) ∧
      (D' : ℝ) < r * (B : ℝ)^(n+1))) ) := by
  intro p hp b hb d
  obtain ⟨m, C, hC, hm, hc, hall⟩ := u27JointGridExceptional hp b hb d
  refine ⟨m, C, hC, hm, hc, ?_⟩
  intro κ _ _ D grid hg
  obtain ⟨hsmall, hsub, _⟩ := hall κ D grid hg
  refine ⟨hsmall, ?_⟩
  filter_upwards [hsub] with layer hl
  refine ⟨hl.1, ?_⟩
  intro z hz hout
  have no : NoLarge κ b (m layer) z := by
    by_contra hn
    exact hout (Finset.mem_filter.mp (hl.2 (Finset.mem_filter.mpr ⟨hz, Or.inl hn⟩))).2
  refine ⟨u27NoLargeImpliesNoEqual κ b (m layer) z no, ?_⟩
  intro N n B _ e he W v T t hB hbound S _ hindex U hU g M hg' hd r hr
  exact u27_actual_both_indices b z no e he W v T t hB hbound S hindex U hU g M hg' hd r hr

end Q484.Tensor
