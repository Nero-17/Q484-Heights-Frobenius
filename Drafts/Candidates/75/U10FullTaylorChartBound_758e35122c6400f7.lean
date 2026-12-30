import Q484.MixedSlots.ThreeGridExpansion
import Q484.Local.Iteration
import Q484.Division.IntegralNorm
import Q484.Local.GroupDenominator

open Q484.ChartPhysical Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
open scoped Classical
theorem Q484.Mixed.u10FullTaylorChartBound :
open Q484.ChartPhysical Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial in
open scoped Classical in
∀ {K A R Vars ι : Type} [Field K] [NormedField A] [CharZero A]
  [IsUltrametricDist A] [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] A]
  [CommRing R] [Algebra A R] [Fintype Vars] [Fintype ι] {d : ℕ}
  (u : K →+* A) (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (q : MvPolynomial (Vars ⊕ ι) K) (j : Fin d → ℕ)
  (mark : Vars → R) (coord : ι → R) (w : Vars ⊕ ι → ℝ)
  (b : ℕ) (scale : ℝ) (hb : 0 < b) (hw : ∀ i, 0 < w i),
  let P := nodeDerivativePolynomial (zeroWordD (threeGridField W)) q j
  (∀ e, IsIntegral ℤ ((b:K) * P.coeff e)) →
  (∀ e ∈ P.support, (b:ℝ) * (∏ i ∈ e.support, (w i) ^ e i) ≤ (2:ℝ)^scale) →
  ChartBound (K := A) (Sum.elim mark coord) w
    (eval₂Hom (eval₂Hom ((algebraMap A R).comp u) coord) mark (threeGridTaylor W q j))
    ((2:ℝ)^scale) := by
  classical
  intro K A R Vars ι _ _ _ _ _ _ _ _ _ _ d u W q j mark coord w b scale hb hw P hint price
  let Y : Vars ⊕ ι → R := Sum.elim mark coord
  let φ := (algebraMap A R).comp u
  have pack (p : MvPolynomial (Vars ⊕ ι) K) :
      eval₂Hom (eval₂Hom φ coord) mark (threeGridPack p) = eval₂Hom φ Y p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [threeGridPack]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      cases i <;> simp [threeGridPack, Y]
  change ChartBound (K := A) Y w (eval₂Hom (eval₂Hom φ coord) mark (threeGridPack P)) _
  rw [pack, P.as_sum, map_sum]
  have one : ChartBound (K := A) Y w 1 1 := by
    simpa using (ChartBound.scalar (X := Y) (w := w) (1 : A))
  have power (i : Vars ⊕ ι) (n : ℕ) : ChartBound (K := A) Y w (Y i ^ n) (w i ^ n) := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul (.gen i)
  have prod (e : (Vars ⊕ ι) →₀ ℕ) (s : Finset (Vars ⊕ ι)) :
      ChartBound (K := A) Y w (∏ i ∈ s, Y i ^ e i) (∏ i ∈ s, w i ^ e i) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact (power i _).mul ih
  have term (e : (Vars ⊕ ι) →₀ ℕ) (he : e ∈ P.support) :
      ChartBound (K := A) Y w (eval₂Hom φ Y (monomial e (P.coeff e))) ((2:ℝ)^scale) := by
    have hi := Q484.Quant.integral_norm_le_one (IsIntegral.map u.toIntAlgHom (hint e))
    change ‖u ((b:K) * P.coeff e)‖ ≤ 1 at hi
    rw [map_mul, map_natCast, norm_mul] at hi
    have hb' : 0 < ‖(b:A)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hb.ne')
    have hcoeff : ‖u (P.coeff e)‖ ≤ (b:ℝ) := by
      refine le_trans ?_ (padic_integer_inverse_le 3 (L := A) hb)
      rw [← one_div, le_div_iff₀ hb', mul_comm]
      exact hi
    rw [eval₂Hom_monomial]
    exact (((ChartBound.scalar (X := Y) (w := w) (u (P.coeff e))).enlarge hcoeff).mul
      (prod e e.support)).enlarge (price e he)
  suffices ∀ s : Finset ((Vars ⊕ ι) →₀ ℕ), s ⊆ P.support →
      ChartBound (K := A) Y w (∑ e ∈ s, eval₂Hom φ Y (monomial e (P.coeff e))) ((2:ℝ)^scale) from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty]
    have hz : ChartBound (K := A) Y w 0 0 := by
      simpa using (ChartBound.scalar (X := Y) (w := w) (0 : A))
    exact hz.enlarge (by positivity)
  | @insert e s he ih =>
    intro hs
    rw [Finset.sum_insert he]
    exact ((term e (hs (Finset.mem_insert_self _ _))).add
      (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))).enlarge (le_of_eq (max_self _))
