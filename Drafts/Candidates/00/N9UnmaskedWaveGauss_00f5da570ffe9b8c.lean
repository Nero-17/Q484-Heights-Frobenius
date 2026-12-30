import Q484.Local.DiscRowControl
import Q484.Local.DiscLetterTransfer
import Q484.Local.DiscGauss
import Q484.Criterion.SpecializeEval
namespace Q484.Local
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.PositiveSection MvPolynomial
theorem n9UnmaskedWaveGauss : open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local Q484.PositiveSection MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F L W : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsUltrametricDist L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l J : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C₀ : RegularChart E.total base ρ} {H δ M m : ℝ}
    {D : Fin n → Γ(E.total.left,C₀.U) → Γ(E.total.left,C₀.U)}
    (_ctrl : jetControl E params good ep C₀ H δ)
    (_hD : SectionDirectionsL (E := E) C₀ params good D)
    (_τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (y : FullGrid (Fin n) N)
    (_rows : ∀ i, rowBound E C₀.U C₀.coord H (receivingPoints E σ (gridBlock 0 label y i)))
    (_hd : 0 < δ) (_hd1 : δ ≤ 1) (_ht : ‖σ ((y.1.val : F) / N)‖ ≤ 1)
    (v : Fin n → L) (_hv : ∀ i, ‖v i‖ ≤ δ/2)
    (q : W → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (_hq : ∀ w a, ‖σ ((q w).coeff a)‖ ≤ M)
    (_cost : ∀ w, M * (max 1 H) ^ (q w).totalDegree / δ ^ J ≤ (2:ℝ)^m),
    let P := fun w => letterCoeff (q w) (letterCoordinates C₀ 0 label (h.symm (.inl ())) (shiftBlock h) D y)
    let b := fun w (j : Fin l → ℕ) (u : Fin n →₀ ℕ) => zeroSpecialize
      (∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, u i),
        MvPolynomial.C (P w k) * (∏ i, discSubstitution h ((y.1.val : F)/N) i ^ k i).coeff
          (discIndex j (fun i => u i)))
    ∀ w (j : Fin l → ℕ), (∑ i, j i) ≤ J → ∀ u : Fin n →₀ ℕ,
      eval v (MvPolynomial.map σ.toRingHom (b w j u)) =
        discExpansion h (σ ((y.1.val : F)/N)) v (σ ∘ P w) j (fun i => u i) ∧
      ‖eval v (MvPolynomial.map σ.toRingHom (b w j u))‖ *
        δ ^ (∑ i ∈ u.support, u i) ≤ (2 : ℝ)^m := by
  intro K F L W _ _ _ _ _ _ _ _ _ V E ρ _ n N l J _ base params good ep C₀ H δ M m D
  intro ctrl hD τ σ h label y rows hd hd1 ht v hv q hq cost P b w j hj u
  have hM : 0 ≤ M := (norm_nonneg _).trans (hq w 0)
  have hH : 1 ≤ max 1 H := le_max_left _ _
  have hc := letterCoordinates_gauss C₀ 0 label (h.symm (.inl ())) (shiftBlock h)
    D y σ.toRingHom hd.le hd1 hH ht
    (fun keep r t a => (discRowGauss ctrl hD τ σ 0 label y rows keep r t a).trans (le_max_right _ _))
  have ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖ := fun a b => IsUltrametricDist.norm_add_le_max a b
  have hp := discLetterGauss σ.toRingHom ultra (q w) _ hd.le hH hc (hq w)
  have he : eval v (MvPolynomial.map σ.toRingHom (b w j u)) =
      discExpansion h (σ ((y.1.val : F)/N)) v (σ ∘ P w) j (fun i => u i) := by
    dsimp only [b]
    rw [Q484.Criterion.zeroSpecialize_map_eval]
    unfold discExpansion
    simp only [map_sum, map_mul, MvPolynomial.map_C, eval_C, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map]
    simp only [map_prod, map_pow, discSubstitution_map, discSubstitution_eval]
    rfl
  refine ⟨he, ?_⟩
  rw [he]
  have hu : (∑ i ∈ u.support, u i) = ∑ i, u i := by
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  rw [hu]
  have hg := discGauss h (σ ((y.1.val : F)/N)) v (σ ∘ P w) j ultra ht
    (fun i => (hv i).trans (by linarith)) (mul_nonneg hM (pow_nonneg (zero_le_one.trans hH) _))
    hd hd1 hp (fun i => u i)
  exact hg.trans ((div_le_div_of_nonneg_left (mul_nonneg hM (pow_nonneg (zero_le_one.trans hH) _))
    (pow_pos hd _) (pow_le_pow_of_le_one hd.le hd1 hj)).trans (cost w))
end Q484.Local
