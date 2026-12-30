import U27JointGridActualBothIndices
import Q484.Unnumbered.AppASubIndexActualN6
open Q484.MovingCompare Q484.Unnumbered Q484.Stopping Module Q484.Tensor Q484.Tensor.U26 Q484.Tensor.U27Large Filter Asymptotics
open scoped Classical

theorem Q484.Tensor.u27VariableRankPrice56 :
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
          EuclideanSpace ℂ (Fin 3 × Fin 3)) (complexSpace W : Set _) ≤ 1 / 2^(m layer)),
      n+1 ≤ 9 ∧
      (((S.map g.toAddMonoidHom ⊔ T.map
        ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index) : ℝ) ≤
        3^(n+1) * (B : ℝ)^(n+1)))) := by
  intro p hp b hb d
  obtain ⟨m,C,hC,hm,hcop,all⟩ := u27JointGridActualBothIndices hp b hb d
  refine ⟨m,C,hC,hm,hcop,?_⟩
  intro κ _ _ D grid hg
  filter_upwards [(all κ D grid hg).2] with layer hl
  refine ⟨hl.1,?_⟩
  intro z hz hout N n B _ e he W v T t hB bound S _ hS U hU g M hg' hd
  obtain ⟨emb,_⟩ := integralForm_column_basis (fun j => (t j).val.val) (appASubBasisN6 W T t)
  refine ⟨by simpa using Fintype.card_le_of_embedding emb,?_⟩
  let f : lattice W →+ ((Fin 3 × Fin 3) → ZMod N) :=
    (reduceIntegral N).comp (lattice W).toAddSubgroup.subtype
  have full : f.range = (lattice W).toAddSubgroup.map (reduceIntegral N) := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y.val,y.property,hy⟩
    · rintro ⟨y,hy,hxy⟩
      exact ⟨⟨y,hy⟩,hxy⟩
  by_cases one : (S.map g.toAddMonoidHom ⊔ f.range).index = 1
  · obtain ⟨idx,det,_⟩ := appASubIndexActualN6 W v T t f (S.map g.toAddMonoidHom) one
      (B : ℝ) (by exact_mod_cast hB) bound
    rw [show Real.sqrt 9 = 3 by norm_num] at det
    exact (Nat.cast_le.mpr idx).trans det
  · have hi : 1 < (S.map g.toAddMonoidHom ⊔ f.range).index :=
      lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr
        (S.map g.toAddMonoidHom ⊔ f.range).index_ne_zero_of_finite) (Ne.symm one)
    rw [full] at hi
    have upper := ((hl.2 z hz hout).2 e he W v T t hB bound S hS U hU g M hg' hd
      (3^9+1) (by norm_num)).2.1 hi
    let G := AddSubgroup.closure (Set.range fun j => reduceIntegral N (t j).val.val)
    have hin : G ≤ T.map f := by
      apply (AddSubgroup.closure_le (T.map f)).2
      rintro _ ⟨j,rfl⟩
      exact ⟨(t j).val,(t j).property,rfl⟩
    have hsup : S.map g.toAddMonoidHom ⊔ G ≤ S.map g.toAddMonoidHom ⊔ T.map f :=
      sup_le_sup le_rfl hin
    have idx := Nat.le_of_dvd (Nat.pos_of_ne_zero
      (S.map g.toAddMonoidHom ⊔ G).index_ne_zero_of_finite) (AddSubgroup.index_dvd_of_le hsup)
    have price : ((S.map g.toAddMonoidHom ⊔ T.map f).index : ℝ) ≤ (B : ℝ)^(n+1) := by
      exact_mod_cast idx.trans upper.le
    exact price.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
