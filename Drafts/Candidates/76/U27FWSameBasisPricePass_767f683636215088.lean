import Q484.Unnumbered.AppAActualBasisN6
import Q484.Unnumbered.AppAComplexDistanceN6
import Q484.Unnumbered20.SmallBound
import U27FWActualLeastBasisPrice

open Q484.Tensor Q484.Stopping Q484.MovingCompare
open scoped Classical

theorem Q484.Tensor.u27FWSameBasisPricePass : (open Q484.Tensor Q484.Stopping Q484.MovingCompare in open scoped Classical in (∀ {κ : Type} [Fintype κ] [DecidableEq κ]
    {n N m : ℕ} [NeZero N] (e : Option κ ≃ (Fin 3 × Fin 3)) (he : e none = (0,0))
    (W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ)) (v : Module.Basis (Fin (n+1)) ℤ (lattice W))
    (S : AddSubgroup ((Fin 3 × Fin 3) → ZMod N)) [Fintype S] (hm : S.index = m) (b : ℂ)
    (U : Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : (Fin 3 × Fin 3) => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : ((Fin 3 × Fin 3) → ZMod N) ≃+ ((Fin 3 × Fin 3) → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (D : ℝ) (z : ℤ),
    let B : ℕ := Finset.univ.sup (fun i => Finset.univ.sup (fun j => ((v i).val j).natAbs))
    let H := (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1
    1 < D → D ≤ ((S.map g.toAddMonoidHom ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ) →
    9 * Real.log (B : ℝ) ≤ Real.log D →
    Metric.infDist (WithLp.toLp 2 (fun i : (Fin 3 × Fin 3) => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) : EuclideanSpace ℂ (Fin 3 × Fin 3))
      (complexSpace W : Set _) ≤ 1 / 2^(m^4) → appASamplePass κ m z)) := by
  intro κ _ _ n N m _ e he W v S _ hm b U hU g M hg D z B H hD hd hlog hdist
  have hb (i : Fin (n+1)) (j : Fin 3 × Fin 3) : ((v i).val j).natAbs ≤ B := by
    exact (Finset.le_sup (f := fun k => ((v i).val k).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun r => Finset.univ.sup (fun k => ((v r).val k).natAbs))
        (Finset.mem_univ i))
  obtain ⟨_, _, hi, hp⟩ := u27FWActualLeastBasisPrice W v S g D hD hd hlog
  refine appAActualPassN6 e he W v hb S hm b U hU g M hg hi hp z ?_
  exact (appAComplexDistanceN6 e W v (fun i : Fin 3 × Fin 3 =>
    (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) hdist).trans
    (Q484.Unnumbered20.small_error m)
