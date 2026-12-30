import Q484.PositiveSection.ZeroDiscFactorsAccept

open Q484.PositiveSection Q484.Local Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.ReceivingFull NumberField
set_option maxHeartbeats 3500000
theorem Q484.PositiveSection.n4PhysicalDiscRawArch :
open CategoryTheory AlgebraicGeometry NumberField Q484.PositiveSection Q484.Local Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F U : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ)
    (W : Fin l → (Unit ⊕ (Option (Fin n) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (d b : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (aeval (zeroTupleCoord C label x)) (X j) =
        letterCoordinates C 0 label i e Δ x j)
    (height : ℕ) (arch : InfinitePlace F → FullGrid (Fin n) N → Prop),
    (∀ w x, arch w x → rowHeight C 0 label x w.embedding ≤ (N:ℝ)^height) →
    let D := A+J+(d+(A+J)*b)
    let M := zeroDiscHeight ρ n l A J (zeroWordHeight (Unit ⊕ (Option (Fin n) × ρ)) l (A+J) d b H G)
    ∀ (w : InfinitePlace F) u x, arch w x → ∀ j t,
      ‖w.embedding ((discLetter h C label i e Δ (q u) A J x j).coeff t)‖ ≤
        Real.exp (M + (height * Real.log N) * D +
          Real.log (((D:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))) := by
  intro K F U _ _ _ _ V E ρ _ n N l _ base h C label i e Δ q A J W d b H G hd he hc hw hpA hwA hG hjet height arch hheight D M w u x hx j t
  obtain ⟨P,hdeg,hcost,hmax,hev⟩ := zeroWordPresentationMax h C label i e Δ q A J W d b H G hd he hc hw hpA hwA hG hjet
  have hm : 0 ≤ M := by
    obtain ⟨f,a,_,ha,_,_,cost⟩ := hcost
    refine le_trans ?_ (cost ∅)
    simp only [coefficientCost, Finset.sum_empty, zero_add]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (ha w)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hlog := Real.log_nonneg hn
  refine zeroArchCap P D M (height * Real.log N) hdeg hmax hm (by positivity) w (zeroTupleCoord C label x) ?_ _ (hev x _ ⟨u,j,t,rfl⟩)
  intro z
  rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hn)]
  exact (zeroTupleCoordArch C label x w.embedding z).trans (hheight w x hx)
