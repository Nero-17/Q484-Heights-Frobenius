import U27FWActualMinimumAttained
import U27FWActualLeastBasisPrice
import U27FWActualSmallNode

open Q484.Tensor Q484.Stopping Q484.MovingCompare Q484.Unnumbered20 Filter Asymptotics
open scoped Classical

theorem Q484.Tensor.u27SelectedMinimumActualNode : open Q484.Tensor Q484.Stopping Q484.MovingCompare Q484.Unnumbered20 Filter Asymptotics in open scoped Classical in
(∀ {κ : Type} [Fintype κ] [DecidableEq κ] (b : ℂ) (m N : ℕ → ℕ) [hn : ∀ i, NeZero (N i)] (z : ℕ → ℤ) (D : ℕ → ℝ)
(e : ℕ → Option κ ≃ (Fin 3 × Fin 3)) (he : ∀ i, e i none = (0,0))
(W : ℕ → Submodule ℚ ((Fin 3 × Fin 3) → ℚ)) (hr : ∀ i, 0 < Module.finrank ℚ (W i))
(S : ∀ i, AddSubgroup ((Fin 3 × Fin 3) → ZMod (N i))) [enumS : ∀ i, Fintype (S i)] (hm : ∀ i, (S i).index = m i)
(U : ∀ i, Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod (N i))) (Multiplicative (S i) × Fin (m i)) ℂ)
(hU : ∀ i, U i * sampleJets (latticePair (S i)) (latticeNode (fun j : Fin 3 × Fin 3 => sepZ (2*Real.pi*Complex.I) b j.1 j.2)) (m i) = 1)
(g : ∀ i, ((Fin 3 × Fin 3) → ZMod (N i)) ≃+ ((Fin 3 × Fin 3) → ZMod (N i)))
(M : ∀ i, Matrix (Fin 3) (Fin 3) (ZMod (N i)))
(hg : ∀ i x j k, g i x (j,k) = ∑ a, ∑ l, M i j a * M i k l * x (a,l)),
let H := fun i => (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log (m i) / Real.log 2)⌋₊ - 1; let B := fun i => sInf {h : ℕ | ∃ n : ℕ, ∃ v : Module.Basis (Fin (n+1)) ℤ (lattice (W i)), ∀ j k, ((v j).val k).natAbs ≤ h}; let d := fun i => ((S i).map (g i).toAddMonoidHom ⊔ (lattice (W i)).toAddSubgroup.map (reduceIntegral (N i))).index;
(∀ i, Metric.infDist (WithLp.toLp 2 (fun j : Fin 3 × Fin 3 => (sepZ (2*Real.pi*Complex.I) (z i) - ((((z i):ℂ)^2 + H i*z i)/(1+H i)) • sepZ (2*Real.pi*Complex.I) 1) j.1 j.2) : EuclideanSpace ℂ (Fin 3 × Fin 3)) (complexSpace (W i) : Set _) ≤ 1 / 2^((m i)^4)) →
(∀ᶠ i in atTop, 1 < D i ∧ D i ≤ (d i : ℝ)) →
((fun i => Real.log (B i : ℝ)) =o[atTop] (fun i => Real.log (D i))) →
∃ w : ∀ i, SmallNode κ (m i) (z i) (H i),
((fun i => Real.log ((w i).B : ℝ)) =o[atTop] (fun i => Real.log (D i))) ∧
(∀ᶠ i in atTop, ((w i).B : ℝ)^((w i).n+1) ≤ D i ∧ D i ≤ (d i : ℝ)) ∧
∀ i, ∃ n : ℕ, n+1 = Module.finrank ℚ (W i) ∧ ∃ v : Module.Basis (Fin (n+1)) ℤ (lattice (W i)),
B i = Finset.univ.sup (fun j => Finset.univ.sup (fun k => ((v j).val k).natAbs)) ∧
let e := e i; let he := he i; let N := N i; let S := S i; let hm := hm i; let U := U i; let hU := hU i; let g := g i; let M := M i; let hg := hg i; let z := z i; let m := m i; let H := H i; let W := W i; let B := B i; let w := w i; let a := fun j i => (v j).val (e i); let T := (lattice W).toAddSubgroup.map (reduceIntegral N); let h := sepZ (2*Real.pi*Complex.I) b; let x := fun i : Option κ => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2;
    ∃ (s : Fin (n+1) → ℂ)
      (hs : h.transpose = h)
      (lin : LinearIndependent ℂ (fun j => integralForm ℂ (a j)))
      (basis : ∀ i j, (a i j).natAbs ≤ B)
      (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
      (pos : 1 ≤ B)
      (dist : ∀ i, ‖x i - ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^(m^4)),
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Option κ)) - appAEuclideanMapN6 a s‖ ≤ 1 / 2^(m^4) ∧
      
        w = ⟨e,he,N,hn i,S,hm,h,hs,enumS i,⟨U,hU⟩,g,M,hg,n,B,a,lin,basis,T,hT,pos,s,dist⟩) := by
  classical
  intro κ _ _ b m N hn z D e he W hr S enumS hm U hU g M hg H B d hd hD ho
  have point : ∀ i : ℕ, ∃ node : SmallNode κ (m i) (z i) (H i),
      node.B = B i ∧
      (1 < D i → D i ≤ (d i : ℝ) → 9 * Real.log (B i : ℝ) ≤ Real.log (D i) →
        (node.B : ℝ)^(node.n+1) ≤ D i) ∧
      ∃ n : ℕ, n+1 = Module.finrank ℚ (W i) ∧ ∃ v : Module.Basis (Fin (n+1)) ℤ (lattice (W i)),
      B i = Finset.univ.sup (fun j => Finset.univ.sup (fun k => ((v j).val k).natAbs)) ∧
      let e := e i; let he := he i; let N := N i; let S := S i; let hm := hm i; let U := U i; let hU := hU i; let g := g i; let M := M i; let hg := hg i; let z := z i; let m := m i; let H := H i; let W := W i; let B := B i; let w := node; let a := fun j i => (v j).val (e i); let T := (lattice W).toAddSubgroup.map (reduceIntegral N); let h := sepZ (2*Real.pi*Complex.I) b; let x := fun i : Option κ => (sepZ (2*Real.pi*Complex.I) z -
            (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2;
          ∃ (s : Fin (n+1) → ℂ)
            (hs : h.transpose = h)
            (lin : LinearIndependent ℂ (fun j => integralForm ℂ (a j)))
            (basis : ∀ i j, (a i j).natAbs ≤ B)
            (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
            (pos : 1 ≤ B)
            (dist : ∀ i, ‖x i - ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^(m^4)),
            ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Option κ)) - appAEuclideanMapN6 a s‖ ≤ 1 / 2^(m^4) ∧
      
              w = ⟨e,he,N,hn i,S,hm,h,hs,enumS i,⟨U,hU⟩,g,M,hg,n,B,a,lin,basis,T,hT,pos,s,dist⟩ := by
    intro i
    obtain ⟨n, hnW, v, _, hbound, _, hmin⟩ := u27FWActualMinimumAttained (W i) (hr i)
    have beq : B i = Finset.univ.sup (fun j => Finset.univ.sup (fun k => ((v j).val k).natAbs)) := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨n, v, hbound⟩
      · have hw : ∃ n : ℕ, ∃ v : Module.Basis (Fin (n+1)) ℤ (lattice (W i)),
            ∀ j k, ((v j).val k).natAbs ≤ B i :=
          Nat.sInf_mem (show {h : ℕ | ∃ n : ℕ, ∃ v : Module.Basis (Fin (n+1)) ℤ (lattice (W i)),
            ∀ j k, ((v j).val k).natAbs ≤ h}.Nonempty from ⟨_, n, v, hbound⟩)
        obtain ⟨l, u, hu⟩ := hw
        exact hmin _ u _ hu
    obtain ⟨s, hs, lin, hb, ht, hp, dist, norm, node, eq⟩ :=
      u27FWActualSmallNode (e i) (he i) (W i) v (S i) (hm i) b (U i) (hU i)
        (g i) (M i) (hg i) (z i) (hd i)
    refine ⟨node, ?_, ?_, n, hnW, v, beq, ?_⟩
    · rw [eq]
      exact beq.symm
    · intro h1 h2 h3
      rw [beq] at h3
      rw [eq]
      exact (u27FWActualLeastBasisPrice (W i) v (S i) (g i) (D i) h1 h2 h3).1
    · rw [beq]
      exact ⟨s, hs, lin, hb, ht, hp, dist, norm, eq⟩
  choose w hw using point
  have same : (fun i => Real.log ((w i).B : ℝ)) = (fun i => Real.log (B i : ℝ)) :=
    funext fun i => by rw [(hw i).1]
  refine ⟨w, same.symm ▸ ho, ?_, fun i => (hw i).2.2⟩
  filter_upwards [hD, ho.bound (show (0 : ℝ) < 1/9 by norm_num)] with i hi hi'
  change ‖Real.log (B i : ℝ)‖ ≤ 1/9 * ‖Real.log (D i)‖ at hi'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hi.1)] at hi'
  exact ⟨(hw i).2.1 hi.1 hi.2 (by linarith [le_abs_self (Real.log (B i : ℝ))]), hi.2⟩
