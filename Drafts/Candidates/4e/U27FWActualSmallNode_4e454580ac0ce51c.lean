import Q484.Unnumbered.AppAActualBasisN6
import Q484.Unnumbered.AppAComplexDistanceN6
import Q484.Unnumbered.AppAEuclideanN6
import Q484.Unnumbered.AppALatticeJoinN6
import Q484.Unnumbered20.SmallUse
namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Q484.Unnumbered20
open scoped Classical
theorem u27FWActualSmallNode : open Q484.Tensor Q484.Stopping Q484.MovingCompare Q484.Unnumbered20 in open scoped Classical in (∀ {κ : Type} [Fintype κ] [DecidableEq κ]
    {n N m : ℕ} [hn : NeZero N] (e : Option κ ≃ (Fin 3 × Fin 3)) (he : e none = (0,0))
    (W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ)) (v : Module.Basis (Fin (n+1)) ℤ (lattice W))
    (S : AddSubgroup ((Fin 3 × Fin 3) → ZMod N)) [enumS : Fintype S] (hm : S.index = m) (b : ℂ)
    (U : Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : (Fin 3 × Fin 3) => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : ((Fin 3 × Fin 3) → ZMod N) ≃+ ((Fin 3 × Fin 3) → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (z : ℤ),
    let B : ℕ := Finset.univ.sup (fun i => Finset.univ.sup (fun j => ((v i).val j).natAbs))
    let H := (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1
    Metric.infDist (WithLp.toLp 2 (fun i : (Fin 3 × Fin 3) => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) : EuclideanSpace ℂ (Fin 3 × Fin 3))
      (complexSpace W : Set _) ≤ 1 / 2^(m^4) →
    let a := fun j i => (v j).val (e i)
    let T := (lattice W).toAddSubgroup.map (reduceIntegral N)
    let h := sepZ (2*Real.pi*Complex.I) b
    let x := fun i : Option κ => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2
    ∃ (s : Fin (n+1) → ℂ)
      (hs : h.transpose = h)
      (lin : LinearIndependent ℂ (fun j => integralForm ℂ (a j)))
      (basis : ∀ i j, (a i j).natAbs ≤ B)
      (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
      (pos : 1 ≤ B)
      (dist : ∀ i, ‖x i - ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^(m^4)),
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Option κ)) - appAEuclideanMapN6 a s‖ ≤ 1 / 2^(m^4) ∧
      ∃ w : SmallNode κ m z H,
        w = ⟨e,he,N,hn,S,hm,h,hs,enumS,⟨U,hU⟩,g,M,hg,n,B,a,lin,basis,T,hT,pos,s,dist⟩) := by
  have realize {α : Type} (y : α) : ∃ w : α, w = y := ⟨y, rfl⟩
  intro κ _ _ n N m hn e he W v S enumS hm b U hU g M hg z B H hd a T h x
  have bound (i : Fin (n+1)) (j : Fin 3 × Fin 3) : ((v i).val j).natAbs ≤ B := by
    exact le_trans (Finset.le_sup (f := fun k => ((v i).val k).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun l => Finset.univ.sup (fun k => ((v l).val k).natAbs)) (Finset.mem_univ i))
  have pos : 1 ≤ B := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hzero
    apply v.ne_zero 0
    apply Subtype.ext
    funext j
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((bound 0 j).trans hzero.le))
  have hs : h.transpose = h := by
    ext i j
    simp only [h, Matrix.transpose_apply, sepZ, Matrix.of_apply, mul_comm]
  have lin : LinearIndependent ℂ (fun j => integralForm ℂ (a j)) := appAActualBasisN6 e W v
  have hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T :=
    appALatticeJoinN6 (N := N) e W v
  have hdist := appAComplexDistanceN6 e W v
    (fun i : Fin 3 × Fin 3 => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) hd
  obtain ⟨s, hnorm, dist⟩ := (appAEuclideanN6 a x hdist).2
  refine ⟨s, hs, lin, fun i j => bound i (e j), hT, pos, dist, hnorm, ?_⟩
  apply realize
end Q484.Tensor
