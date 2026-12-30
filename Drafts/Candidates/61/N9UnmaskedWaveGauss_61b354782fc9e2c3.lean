import N9DiscSpecializedExpansion
import N9DiscExpansionSupportBudget
import N9ZeroRowSectionGauss
namespace Q484.Local

open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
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
  have ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖ :=
    fun a b => IsUltrametricDist.norm_add_le_max a b
  obtain ⟨_, _, hP⟩ := n9ZeroRowSectionGauss ctrl hD τ σ h label y rows ultra hd hd1 ht
  have he := n9DiscSpecializedExpansion σ.toRingHom h ((y.1.val : F) / N) v P w j u
  refine ⟨he, ?_⟩
  rw [he]
  have bounds := n9DiscExpansionSupportBudget h (σ ((y.1.val : F) / N)) v
    (σ ∘ P w) ultra hd hd1 ht hv (hP (q w) M (hq w)) (cost w) j hj u
  exact bounds.1.trans bounds.2
end Q484.Local
