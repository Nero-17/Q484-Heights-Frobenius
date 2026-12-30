import Q484.MixedSlots.ThreeGridExpansion

open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
theorem Q484.ChartPhysical.u10FullTaylorPackEval :
open Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical in
∀ {K L Vars ι : Type} [Field K] [Field L] [Fintype Vars] [Fintype ι] {d : ℕ}
  (φ : K →+* L) (mark : Vars → L) (coord : ι → L)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (q : MvPolynomial (Vars ⊕ ι) K) (j : Fin d → ℕ),
  eval₂Hom (eval₂Hom φ coord) mark (threeGridTaylor W q j) =
    MvPolynomial.aeval (Sum.elim mark coord)
      (MvPolynomial.map φ (nodeDerivativePolynomial (zeroWordD (threeGridField W)) q j)) := by
  intro K L Vars ι _ _ _ _ d φ mark coord W q j
  have pack (p : MvPolynomial (Vars ⊕ ι) K) :
      eval₂Hom (eval₂Hom φ coord) mark (threeGridPack p) =
        MvPolynomial.aeval (Sum.elim mark coord) (MvPolynomial.map φ p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [threeGridPack]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp, map_X, aeval_X]
      cases i <;> simp [threeGridPack]
  exact pack (nodeDerivativePolynomial (zeroWordD (threeGridField W)) q j)
