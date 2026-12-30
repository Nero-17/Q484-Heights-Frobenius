import Q484.Local.DiscGridTransfer
import Q484.Criterion.SpecializeEval
namespace Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local Q484.PositiveSection MvPolynomial
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
theorem n9GridDiscHasSum : (open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local Q484.PositiveSection MvPolynomial in open scoped CategoryTheory.MonObj Classical in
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
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M),
    let P := letterCoeff q (letterCoordinates C 0 label (h.symm (.inl ())) (shiftBlock h) D y)
    let b := fun (j : Fin l → ℕ) (u : Fin n →₀ ℕ) => zeroSpecialize
      (∑ k ∈ discIndices l ((∑ i, j i) + ∑ i, u i),
        MvPolynomial.C (P k) * (∏ i, discSubstitution h ((y.1.val : F)/N) i ^ k i).coeff
          (discIndex j (fun i => u i)))
    ∀ j : Fin l → ℕ, HasSum (fun u : Fin n →₀ ℕ =>
      eval v (MvPolynomial.map σ.toRingHom (b j u)) * ∏ i ∈ u.support, v i ^ u i)
      (σ (letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x) j))) := by
  intro K F L _ _ _ _ _ _ _ _ _ _ V E ρ _ n N l _ base params good ep C H δ M D
  intro ctrl hD τ σ h Q label x y v hxy fixed zero marked add ultra hd hd1 ht hv rx ry q hq P b j
  obtain ⟨hx,hsx⟩ := discRowControl ctrl hD τ σ Q label x rx
  obtain ⟨hy,hsy⟩ := discRowControl ctrl hD τ σ 0 label y ry
  let c := σ.toRingHom ((x.1.val : F) / N)
  have hc : c = (x.1.val : L) / N := by
    dsimp [c]
    rw [map_div₀,map_natCast,map_natCast]
  have hct : ‖c‖ ≤ 1 := hc.symm ▸ ht
  let R := letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x)
  have hcoord := letterCoordinates_gauss C 0 label (h.symm (.inl ())) (shiftBlock h)
    D y σ.toRingHom hd.le hd1 (le_max_left 1 H) (by rw [← hxy]; exact hct)
    (fun _ r t m => (((hsy r).choose_spec t).1 m).trans (le_max_right 1 H))
  have hp := discLetterGauss σ.toRingHom ultra q _ hd.le (le_max_left 1 H) hcoord hq
  have agree (ξ : Fin l → L) (hξ : ‖ξ‖ ≤ δ / 2) :
      ∃ z : L, HasSum (fun k => σ (R k) * ∏ i, ξ i ^ k i) z ∧
        HasSum (fun k => σ (P k) * ∏ i, (ξ i + discOffset h c v i) ^ k i) z := by
    have hm : receivingPoints E σ (gridBlock Q label x none) =
        receivingPoints E σ (gridBlock 0 label y none) + ep (fun u => c * v u) := by
      rw [hc]
      exact marked
    have hs := discOffsetSeries h E C D σ ep Q label x y hx hy hxy c v zero hm fixed
      hd hct hv add hsx hsy ξ hξ
    choose z hz using hs
    let Z := Sum.elim (fun _ : Unit => c + ξ (h.symm (.inl ())))
      (fun r : Option (Fin n) × ρ => z r.1 r.2)
    exact ⟨_,discCoordinateEval h C label D σ.toRingHom q Z Q 0 x y hx hy hxy ξ v rfl
      (fun r t => (hz r t).1) (fun r t => (hz r t).2)⟩
  have hw : ‖discOffset h c v‖ ≤ δ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr ?_
    intro i
    obtain ⟨u,rfl⟩ := h.symm.surjective i
    rcases u with ⟨⟩ | ⟨_ | t,r⟩ <;> simp only [discOffset, Equiv.apply_symm_apply, norm_zero]
    · exact (half_pos hd).le
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hct).trans (hv r)
    · exact (half_pos hd).le
  let g := fun ξ : Fin l → L => ∑' k, σ (R k) * ∏ i, ξ i ^ k i
  have transSum : HasSum (fun k => σ (P k) *
      (∏ i, (X i + MvPolynomial.C (discOffset h c v i)) ^ k i).coeff
        (Finsupp.equivFunOnFinite.symm j)) (σ (R j)) := by
    refine discUnique (σ ∘ P) (σ ∘ R) (discOffset h c v) g (half_pos hd) ?_ ?_ j
    · intro ξ hξ
      obtain ⟨_,hs,_⟩ := agree ξ hξ
      exact hs.summable.hasSum
    · intro ξ hξ
      obtain ⟨z,hs,hts⟩ := agree ξ hξ
      have he : g ξ = z := hs.tsum_eq
      rw [he]
      exact discTranslatedEval _ _ (σ ∘ P)
        (discTranslatedDouble _ _ (σ ∘ P) ultra (half_pos hd) (half_lt_self hd) hw hξ hp) hts
  have hs := discDouble h c v (σ ∘ P) j ultra hd hd1 (half_pos hd) (half_lt_self hd) hct hv hp
  have hf := discFubini h c v (σ ∘ P) j hs transSum
  refine (Finsupp.equivFunOnFinite.hasSum_iff.mpr hf).congr_fun ?_
  intro u
  have hu : (∏ i ∈ u.support, v i ^ u i) = ∏ i, v i ^ u i :=
    Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi,pow_zero])
  rw [hu]
  have he : eval v (MvPolynomial.map σ.toRingHom (b j u)) =
      discExpansion h c v (σ ∘ P) j (fun i => u i) := by
    dsimp only [b]
    rw [Q484.Criterion.zeroSpecialize_map_eval]
    unfold discExpansion
    rw [← hxy]
    simp only [map_sum,map_mul,MvPolynomial.map_C,eval_C,Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← MvPolynomial.coeff_map,← MvPolynomial.coeff_map]
    simp only [map_prod,map_pow,discSubstitution_map,discSubstitution_eval]
    rfl
  rw [he]
  rfl
end Q484.Local
