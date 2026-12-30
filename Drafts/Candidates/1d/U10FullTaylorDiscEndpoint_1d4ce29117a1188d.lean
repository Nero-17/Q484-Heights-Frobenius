import Q484.Local.DiscDouble
import Q484.Local.DiscFubini
import Q484.Local.DiscGauss
import Q484.Mixed.AbelianLayer
import Q484.Local.FlowBall
import Q484.Criterion.SpecializeEval
import Q484.Local.DiscExpansion
import U10FullTaylorFixedDisc
import U10FullTaylorDiscLayers
import U10FullTaylorDiscLayerEval
import Q484.Local.DiscGridTransfer
import Q484.Local.DiscRowControl
import Q484.Local.DiscLetterTransfer
import U10FullTaylorDiscJoint

open CategoryTheory AlgebraicGeometry Q484.Local Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.PositiveSection Q484.Mixed MvPolynomial Filter
open scoped CategoryTheory.MonObj Classical Topology
set_option maxHeartbeats 4000000
theorem Q484.Local.u10FullTaylorDiscEndpoint :
open CategoryTheory AlgebraicGeometry Q484.Local Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.PositiveSection Q484.Mixed MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ M : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (x y : FullGrid (Fin n) N) (v : Fin n → L)
    (hxy : x.1 = y.1) (fixed : ∀ c, x.2.2 c = y.2.2 c)
    (zero : ep 0 = 0)
    (marked : receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label y none) + ep (((x.1.val : L)/N) • v))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ‖(x.1.val : L)/N‖ ≤ 1)
    (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (rx : ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label x j)))
    (ry : ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (J : ℕ) (j : Fin l → ℕ) (hj : (∑ i, j i) ≤ J)
    (z : L) (dir : Fin n → L), ‖z‖ < δ → ‖dir‖ ≤ 1 → (∀ i, v i = dir i * z) →
    let P := letterCoeff q (letterCoordinates C 0 label (h.symm (.inl ())) (shiftBlock h) D y)
    let A := abelianLayer (discExpansion h (σ ((y.1.val : F)/N)) v (σ.toRingHom ∘ P) j) dir
    (∀ r : ℕ, ‖A r‖ * δ ^ r ≤ M * (max 1 H)^q.totalDegree / δ ^ (∑ i, j i)) ∧
    HasSum (fun r : ℕ => A r * z ^ r)
      (σ (letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) j)) ∧
    ∀ cut : ℕ, eval v (MvPolynomial.map σ.toRingHom
      (zeroSpecialize (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D q cut J y j))) =
      ∑ r ∈ Finset.range (cut + 1), A r * z ^ r := by
  intro K F L _ _ _ _ _ _ _ _ _ _ V E ρ _ n N l _ base params good ep C H δ M D
    ctrl hD τ σ h Q label x y v hxy fixed zero marked add ultra hd hd1 ht hv rx ry q hq J j hj
    z dir hz hdir hvz P A
  obtain ⟨hy,_⟩ := discRowControl ctrl hD τ σ 0 label y ry
  have ht' : ‖σ.toRingHom ((y.1.val : F)/N)‖ ≤ 1 := by
    rw [← hxy, map_div₀, map_natCast, map_natCast]
    exact ht
  have hc := letterCoordinates_gauss C 0 label (h.symm (.inl ())) (shiftBlock h) D y
    σ.toRingHom hd.le hd1 (le_max_left 1 H) ht' (fun keep r t m =>
      (discRowGauss ctrl hD τ σ 0 label y ry keep r t m).trans (le_max_right 1 H))
  have hg := discLetterGauss σ.toRingHom ultra q _ hd.le (le_max_left 1 H) hc hq
  have hm : 0 ≤ M := (norm_nonneg _).trans (hq 0)
  have hH : 0 ≤ max 1 H := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨bound, _, series, partials⟩ := u10FullTaylorDiscJoint σ.toRingHom h
    ((y.1.val : F)/N) P J j δ (M * (max 1 H)^q.totalDegree) z dir v hj hd hd1
    (mul_nonneg hm (pow_nonneg hH _)) ultra ht' hz hdir hvz hg
  have he (cut : ℕ) : eval v (MvPolynomial.map σ.toRingHom
      (zeroSpecialize (discLetter h C label (h.symm (.inl ())) (shiftBlock h) D q cut J y j))) =
      ∑ r ∈ Finset.range (cut + 1), A r * z ^ r := by
    rw [discLetter, if_pos hy]
    exact partials cut
  refine ⟨bound, ?_, he⟩
  have hs := series z hz
  have hlim : Tendsto (fun cut : ℕ => ∑ r ∈ Finset.range (cut+1), A r * z ^ r)
      atTop (𝓝 (σ (letterCoeff q (letterCoordinates C Q label
        (h.symm (.inl ())) (shiftBlock h) D x) j))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).comp
      (tendsto_add_atTop_nat 1)
    have hup := hpow.const_mul (M * (max 1 H)^q.totalDegree / δ ^ J)
    rw [mul_zero] at hup
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ hup
    intro cut
    change ‖(∑ r ∈ Finset.range (cut+1), A r * z ^ r) - _‖ ≤ _
    rw [← he cut, Q484.Criterion.zeroSpecialize_map_eval]
    exact discGridTransfer ctrl hD τ σ h Q label x y v hxy fixed zero marked add ultra
      hd hd1 ht hv rx ry q hq cut J j hj
  have eq := tendsto_nhds_unique (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hlim
  exact eq ▸ hs
