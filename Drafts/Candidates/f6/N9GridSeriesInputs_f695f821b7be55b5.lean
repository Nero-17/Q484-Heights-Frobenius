import Q484.Local.DiscGridTransfer
namespace Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local MvPolynomial
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n9GridSeriesInputs : (open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local MvPolynomial in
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
    (ry : ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y j))),
    ∃ (hx : chartKeep C Q label x) (hy : chartKeep C 0 label y),
      (∀ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
        (∀ m, ‖σ (q.coeff m)‖ ≤ M) →
        ∀ k, ‖σ (letterCoeff q (letterCoordinates C 0 label (h.symm (.inl ())) (shiftBlock h) D y) k)‖ *
          δ ^ (∑ i, k i) ≤ M * (max 1 H) ^ q.totalDegree) ∧
      ∀ ξ : Fin l → L, ‖ξ‖ ≤ δ/2 → ∀ r t, ∃ z : L,
      HasSum (fun k => σ (sectionJet C D (gridBlock Q label x r)
        (hx r) (C.coord t) k) * ∏ u, ξ (shiftBlock h r u) ^ k u) z ∧
      HasSum (fun k => σ (sectionJet C D (gridBlock 0 label y r)
        (hy r) (C.coord t) k) * ∏ u, (ξ + discOffset h (σ ((x.1.val : F) / N)) v)
          (shiftBlock h r u) ^ k u) z) := by
  intro K F L _ _ _ _ _ _ _ _ _ _ V E ρ _ n N l _ base params good ep C H δ M D
  intro ctrl hD τ σ h Q label x y v hxy fixed zero marked add ultra hd hd1 ht hv rx ry
  obtain ⟨hx,hsx⟩ := discRowControl ctrl hD τ σ Q label x rx
  obtain ⟨hy,hsy⟩ := discRowControl ctrl hD τ σ 0 label y ry
  have ht' : σ ((x.1.val : F)/N) = (x.1.val : L)/N := by
    rw [map_div₀, map_natCast, map_natCast]
  refine ⟨hx, hy, ?_, ?_⟩
  · intro q hq
    have hty : ‖σ.toRingHom ((y.1.val : F)/N)‖ ≤ 1 := by
      rw [← hxy]
      change ‖σ ((x.1.val : F)/N)‖ ≤ 1
      rw [ht']
      exact ht
    have hc := letterCoordinates_gauss C 0 label (h.symm (.inl ())) (shiftBlock h)
      D y σ.toRingHom hd.le hd1 (le_max_left 1 H) hty
      (fun _ r t m => (((hsy r).choose_spec t).1 m).trans (le_max_right 1 H))
    exact discLetterGauss σ.toRingHom ultra q _ hd.le (le_max_left 1 H) hc hq
  · rw [ht']
    exact discOffsetSeries h E C D σ ep Q label x y hx hy hxy _ v zero marked fixed
      hd ht hv add hsx hsy
end Q484.Local
