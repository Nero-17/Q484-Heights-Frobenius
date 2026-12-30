import Q484.Local.DiscRowControl
import Q484.Local.DiscOffsetSeries
import Q484.Local.DiscCoordinates
import Q484.Local.DiscLetterGauss
namespace Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
theorem n9ZeroRowSectionGauss : (open CategoryTheory AlgebraicGeometry Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (y : FullGrid (Fin n) N)
    (ry : ∀ r, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y r)))
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ‖σ ((y.1.val : F)/N)‖ ≤ 1),
    ∃ hy : chartKeep C 0 label y,
      (∀ r, discSectionSeries E C D σ ep H δ (gridBlock 0 label y r) (hy r)) ∧
      ∀ (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) (M : ℝ),
        (∀ a, ‖σ (q.coeff a)‖ ≤ M) →
        ∀ k, ‖σ (letterCoeff q (letterCoordinates C 0 label (h.symm (.inl ())) (shiftBlock h) D y) k)‖ *
          δ ^ (∑ i, k i) ≤ M * (max 1 H) ^ q.totalDegree) := by
  intro K F L _ _ _ _ _ _ _ _ V E ρ _ n N l _ base params good ep C H δ D
  intro ctrl hD τ σ h label y ry ultra hd hd1 ht
  obtain ⟨hy,hsy⟩ := discRowControl ctrl hD τ σ 0 label y ry
  refine ⟨hy,hsy,?_⟩
  intro q M hq
  have hc := letterCoordinates_gauss C 0 label (h.symm (.inl ())) (shiftBlock h)
    D y σ.toRingHom hd.le hd1 (le_max_left 1 H) ht
    (fun _ r t m => (((hsy r).choose_spec t).1 m).trans (le_max_right 1 H))
  exact discLetterGauss σ.toRingHom ultra q _ hd.le (le_max_left 1 H) hc hq
end Q484.Local
