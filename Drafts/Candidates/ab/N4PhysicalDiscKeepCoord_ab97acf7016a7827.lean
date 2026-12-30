import Q484.MixedFull.MixedDiscWordEnvelope

open CategoryTheory AlgebraicGeometry NumberField Q484.Mixed Q484.ReceivingFull Q484.Local Q484.Readout Q484.PositiveSection Q484.Geometry Q484.Arch Q484.Spread MvPolynomial
open scoped CategoryTheory.MonObj Classical Fin.CommRing
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem Q484.Mixed.n4PhysicalDiscKeepCoord :
open CategoryTheory AlgebraicGeometry NumberField Q484.Mixed Q484.ReceivingFull Q484.Local Q484.Readout Q484.PositiveSection Q484.Geometry Q484.Arch Q484.Spread MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (Q : fieldRows E.total F) (H : ℝ),
    jointEnvelope (K := F) (fun z => ∃ y : Q484.Readout.GridBlock (Fin n) N,
      ∃ hx : chartKeep C Q label (0,y), ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock Q label (0,y) j).toMul.left (hx j) = z) H →
    jointEnvelope (K := F) (fun z => ∃ x, chartKeep C 0 label x ∧ ∃ j,
      zeroTupleCoord C label x j = z) (H + Real.log N) := by
  intro K F _ _ _ _ V E ρ _ n N _ base C label Q H h
  have hzero : jointEnvelope (K := F) (fun z => ∃ x : FullGrid (Fin n) N,
      ∃ hx : chartKeep C 0 label x, ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) H := by
    refine h.mono ?_ le_rfl
    rintro z ⟨x, hz⟩
    refine ⟨x.2, ?_⟩
    have hb : gridBlock Q label (0,x.2) = gridBlock 0 label x := by
      funext j
      cases j <;> simp [gridBlock]
    simpa only [chartKeep, hb] using hz
  obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := hzero
  have hc (s) : coefficientCost s f (fun _ => 0) ≤ H - coefficientCost ∅ (fun _ => 0) a := by
    rw [le_sub_iff_add_le]
    simpa [coefficientCost] using hcost s
  obtain ⟨g,hg,hs,hle,ht⟩ := letterGoodFiniteRatio N f _ hf hc
  refine ⟨g,a,hg,ha,?_,?_,?_⟩
  · rintro v _ ⟨x,_,j,rfl⟩
    exact zeroTupleCoordFinite C label x v (Real.exp_pos _).le (ht v x.1.val)
      (fun hx k u => (hfin v _ ⟨x,hx,k,u,rfl⟩).trans (Real.exp_le_exp.mpr (hle v))) j
  · rintro w _ ⟨x,hx,j,rfl⟩
    rw [zeroTupleCoord, dif_pos hx]
    rcases j with _ | ⟨j,u⟩
    · change ‖w.embedding ((x.1.val : F) / N)‖ ≤ _
      rw [map_div₀, map_natCast, map_natCast, norm_div, Complex.norm_natCast,
        Complex.norm_natCast]
      have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
      exact ((div_le_one hN).mpr (Nat.cast_le.mpr x.1.isLt.le)).trans
        (Real.one_le_exp (ha w))
    · exact harch w _ ⟨x,hx,j,u,rfl⟩
  · intro s
    have hc' := hs s
    simp only [coefficientCost, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
      zero_add, add_zero] at hc' ⊢
    linarith only [hc']
