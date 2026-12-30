import N9GridSeriesInputs
import N9DiscAllLetterAgree
import N9DiscExpansionHasSum
import Q484.Criterion.SpecializeEval
namespace Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local Q484.PositiveSection MvPolynomial
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n9GridSharedLetterSeries : (open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local Q484.PositiveSection MvPolynomial in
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
    (∀ ξ : Fin l → L, ‖ξ‖ ≤ δ/2 →
    ∃ Z : Unit ⊕ (Option (Fin n) × ρ) → L,
      Z (.inl ()) = σ ((x.1.val : F) / N) + ξ (h.symm (.inl ())) ∧
      ∀ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
      HasSum (fun k => σ (letterCoeff q (letterCoordinates C Q label
        (h.symm (.inl ())) (shiftBlock h) D x) k) * ∏ a, ξ a ^ k a)
        (eval Z (MvPolynomial.map σ q)) ∧
      HasSum (fun k => σ (letterCoeff q (letterCoordinates C 0 label
        (h.symm (.inl ())) (shiftBlock h) D y) k) *
          ∏ a, (ξ + discOffset h (σ ((x.1.val : F) / N)) v) a ^ k a)
        (eval Z (MvPolynomial.map σ q))) ∧
    ∀ (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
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
  intro ctrl hD τ σ h Q label x y v hxy fixed zero marked add ultra hd hd1 ht hv rx ry
  obtain ⟨hx,hy,hP,hs⟩ := n9GridSeriesInputs (M := M) ctrl hD τ σ h Q label x y v
    hxy fixed zero marked add ultra hd hd1 ht hv rx ry
  have hagree := n9DiscAllLetterAgree (δ := δ) h C Q label D x y σ.toRingHom v hx hy hxy hs
  refine ⟨hagree, ?_⟩
  intro q hq P b j
  let c := σ.toRingHom ((x.1.val : F) / N)
  let R := letterCoeff q (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D x)
  have hct : ‖c‖ ≤ 1 := by
    change ‖σ ((x.1.val : F) / N)‖ ≤ 1
    rw [map_div₀, map_natCast, map_natCast]
    exact ht
  have hsum := n9DiscExpansionHasSum h c v (σ ∘ P) (σ ∘ R) ultra hd hd1 hct hv
    (hP q hq) (half_pos hd) (by
      intro ξ hξ
      obtain ⟨Z,_,hz⟩ := hagree ξ hξ
      exact ⟨_, hz q⟩) j
  refine hsum.congr_fun ?_
  intro u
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
end Q484.Local
