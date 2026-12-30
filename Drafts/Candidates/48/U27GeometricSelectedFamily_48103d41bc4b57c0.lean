import U27SelectedMinimumActualNode
import U27FWSelectedSequenceExceptional

open Q484.MovingCompare Q484.Tensor Q484.Tensor.U26 Q484.Unnumbered20 Q484.Stopping Filter Asymptotics
open scoped Classical

theorem Q484.Tensor.u27GeometricSelectedFamily : open Q484.MovingCompare Q484.Tensor Q484.Tensor.U26 Q484.Unnumbered20 Q484.Stopping Filter Asymptotics in open scoped Classical in
(∀ (κ : Type) [Fintype κ] [DecidableEq κ] (b : ℂ) (m : ℕ → ℕ) (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop),
  (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (z : ℕ → ℤ), (∀ i, z i ∈ grid (φ i) ∧ passes (φ i) (z i) ∧ ¬ exceptional (m (φ i)) (z i)) → ∃ (k : ℕ) (D : ℕ → ℝ) (N : ℕ → ℕ) (hn : ∀ i, NeZero (N i)), let m := fun i : ℕ => m (φ (i+k)); let z := fun i : ℕ => z (i+k); letI : ∀ i, NeZero (N i) := hn; ∃ (e : ℕ → Option κ ≃ (Fin 3 × Fin 3)) (he : ∀ i, e i none = (0,0)) (W : ℕ → Submodule ℚ ((Fin 3 × Fin 3) → ℚ)) (hr : ∀ i, 0 < Module.finrank ℚ (W i)) (S : ∀ i, AddSubgroup ((Fin 3 × Fin 3) → ZMod (N i))) (enumS : ∀ i, Fintype (S i)), letI : ∀ i, Fintype (S i) := enumS; ∃ (hm : ∀ i, (S i).index = m i) (U : ∀ i, Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod (N i))) (Multiplicative (S i) × Fin (m i)) ℂ) (hU : ∀ i, U i * sampleJets (latticePair (S i)) (latticeNode (fun j : Fin 3 × Fin 3 => sepZ (2*Real.pi*Complex.I) b j.1 j.2)) (m i) = 1) (g : ∀ i, ((Fin 3 × Fin 3) → ZMod (N i)) ≃+ ((Fin 3 × Fin 3) → ZMod (N i))) (M : ∀ i, Matrix (Fin 3) (Fin 3) (ZMod (N i))) (hg : ∀ i x j k, g i x (j,k) = ∑ a, ∑ l, M i j a * M i k l * x (a,l)), let H := fun i => (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊ - 1; let B := fun i => sInf {h : ℕ | ∃ n : ℕ, ∃ v : Module.Basis (Fin (n+1)) ℤ (lattice (W i)), ∀ j k, ((v j).val k).natAbs ≤ h}; let d := fun i => ((S i).map (g i).toAddMonoidHom ⊔ (lattice (W i)).toAddSubgroup.map (reduceIntegral (N i))).index; (∀ i, Metric.infDist (WithLp.toLp 2 (fun j : Fin 3 × Fin 3 => (sepZ (2*Real.pi*Complex.I) (z i) - ((((z i):ℂ)^2 + H i*z i)/(1+H i)) • sepZ (2*Real.pi*Complex.I) 1) j.1 j.2) : EuclideanSpace ℂ (Fin 3 × Fin 3)) (complexSpace (W i) : Set _) ≤ 1 / 2^((m i)^4)) ∧ (∀ᶠ i in atTop, 1 < D i ∧ D i ≤ (d i : ℝ)) ∧ ((fun i => Real.log (B i : ℝ)) =o[atTop] (fun i => Real.log (D i)))) →
  (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (z : ℕ → ℤ),
 (∀ i, z i ∈ grid (φ i) ∧ passes (φ i) (z i) ∧ ¬ exceptional (m (φ i)) (z i)) →
 ∃ (k : ℕ) (D : ℕ → ℝ)
 (x : ∀ i : ℕ, SmallNode κ (m (φ (i+k))) (z (i+k)) (U25.height (m (φ (i+k))))),
 (∀ᶠ i in atTop, (x i).h = sepZ (2*Real.pi*Complex.I) b) ∧
 (∀ᶠ i in atTop, 1 < D i) ∧
 (∀ᶠ i in atTop, D i ≤ (((x i).S.map (x i).g.toAddMonoidHom ⊔ (x i).T).index : ℝ)) ∧
 ((fun i => Real.log ((x i).B : ℝ)) =o[atTop] (fun i => Real.log (D i))))) := by
  classical
  intro κ _ _ b m grid passes family φ hφ z bad
  obtain ⟨k,D,N,hn,data⟩ := family φ hφ z bad
  letI : ∀ i, NeZero (N i) := hn
  obtain ⟨e,he,W,hr,S,enumS,rest⟩ := data
  letI : ∀ i, Fintype (S i) := enumS
  obtain ⟨hm,U,hU,g,M,hg,hdist,hscale,hlog⟩ := rest
  obtain ⟨x,hxlog,_,realize⟩ := u27SelectedMinimumActualNode
    b (fun i => m (φ (i+k))) N (fun i => z (i+k)) D e he W hr S hm U hU g M hg hdist hscale hlog
  refine ⟨k,D,x,?_,hscale.mono (fun _ hi => hi.1),?_,hxlog⟩
  · apply Filter.Eventually.of_forall
    intro i
    obtain ⟨n,_,v,_,s,hs,lin,basis,hT,pos,dist,_,eq⟩ := realize i
    exact congrArg (fun w : SmallNode κ (m (φ (i+k))) (z (i+k)) (U25.height (m (φ (i+k)))) => w.h) eq
  · filter_upwards [hscale] with i hi
    obtain ⟨n,_,v,_,s,hs,lin,basis,hT,pos,dist,_,eq⟩ := realize i
    rw [eq]
    exact hi.2
