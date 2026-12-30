import Q484.Local.DiscCoordinateEval
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial
set_option maxHeartbeats 1400000
theorem n9DiscAllLetterAgree : (open CategoryTheory AlgebraicGeometry Q484.Local Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial in
open scoped CategoryTheory.MonObj Classical in
∀ {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (x y : FullGrid (Fin n) N) (σ : F →+* L) (v : Fin n → L)
    {δ : ℝ} (hx : chartKeep C Q label x) (hy : chartKeep C 0 label y)
    (hxy : x.1 = y.1)
    (hs : ∀ ξ : Fin l → L, ‖ξ‖ ≤ δ/2 → ∀ r t, ∃ z : L,
      HasSum (fun k => σ (sectionJet C D (gridBlock Q label x r)
        (hx r) (C.coord t) k) * ∏ u, ξ (shiftBlock h r u) ^ k u) z ∧
      HasSum (fun k => σ (sectionJet C D (gridBlock 0 label y r)
        (hy r) (C.coord t) k) * ∏ u, (ξ + discOffset h (σ ((x.1.val : F) / N)) v)
          (shiftBlock h r u) ^ k u) z),
    ∀ ξ : Fin l → L, ‖ξ‖ ≤ δ/2 →
    ∃ Z : Unit ⊕ (Option (Fin n) × ρ) → L,
      Z (.inl ()) = σ ((x.1.val : F) / N) + ξ (h.symm (.inl ())) ∧
      ∀ q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
      HasSum (fun k => σ (letterCoeff q (letterCoordinates C Q label
        (h.symm (.inl ())) (shiftBlock h) D x) k) * ∏ a, ξ a ^ k a)
        (eval Z (MvPolynomial.map σ q)) ∧
      HasSum (fun k => σ (letterCoeff q (letterCoordinates C 0 label
        (h.symm (.inl ())) (shiftBlock h) D y) k) *
          ∏ a, (ξ + discOffset h (σ ((x.1.val : F) / N)) v) a ^ k a)
        (eval Z (MvPolynomial.map σ q))) := by
  intro K F L _ _ _ _ _ _ V E ρ _ n N l _ base h C Q label D x y σ v δ hx hy hxy hs ξ hξ
  choose z hz using hs ξ hξ
  let Z := Sum.elim (fun _ : Unit => σ ((x.1.val : F) / N) + ξ (h.symm (.inl ())))
    (fun r : Option (Fin n) × ρ => z r.1 r.2)
  refine ⟨Z, rfl, ?_⟩
  intro q
  exact discCoordinateEval h C label D σ q Z Q 0 x y hx hy hxy ξ v rfl
    (fun r t => (hz r t).1) (fun r t => (hz r t).2)
end Q484.Local
