import Q484.PositiveSection.ZeroQEnvelope
import Q484.Local.Iteration
import Q484.Local.GroupDenominator
import Q484.Quant.Loss

open Q484.Local MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 2400000
theorem Q484.Local.u10FullTaylorInitialPrice :
open Q484.Local MvPolynomial in
open scoped Classical in
∀ {F L I V U : Type} [Field F] [NumberField F] [NormedField L] [CharZero L]
  [IsUltrametricDist L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
  (φ : F →+* L) (q : U → MvPolynomial I F) (bits : U → ℕ)
  (bitsMax D : ℕ) (root : F), root ^ 2 = -1 →
  (∀ u, bits u ≤ bitsMax) →
  (∀ u, (q u).totalDegree ≤ D) →
  (∀ u m, ∃ a c : ℤ, (2 : F) ^ bits u * (q u).coeff m =
    (a : F) + (c : F) * root) →
  ∀ (e : I → V) (w : V → ℝ) (H : ℝ), 1 ≤ H →
  (∀ i, w (e i) ≤ H) →
  ∀ u, ChartBound (K := L) (X : V → MvPolynomial V L) w
    (MvPolynomial.map φ (MvPolynomial.rename e (q u))) ((2 : ℝ)^bitsMax * H^D) := by
  intro F L I V U _ _ _ _ _ p _ _ φ q bits bitsMax D root hr hb hd hden e w H hH hw u
  classical
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have coeffBound (m : I →₀ ℕ) : ‖φ ((q u).coeff m)‖ ≤ (2 : ℝ)^bitsMax := by
    let b := (2 : ℕ)^bitsMax
    have hbp : 0 < b := pow_pos (by decide) _
    obtain ⟨a, ha⟩ := Q484.PositiveSection.zeroQClear hr (hb u) (hden u m)
      (↑b : 𝓞 F) (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at ha
    have hint : IsIntegral ℤ ((b:F) * (q u).coeff m) := by
      rw [ha]
      exact a.property
    have hi := Q484.Quant.integral_norm_le_one (IsIntegral.map φ.toIntAlgHom hint)
    change ‖φ ((b:F) * (q u).coeff m)‖ ≤ 1 at hi
    rw [map_mul, map_natCast, norm_mul] at hi
    have hh : 0 < ‖(b:L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hbp.ne')
    have ht : ‖φ ((q u).coeff m)‖ ≤ (b:ℝ) := by
      refine le_trans ?_ (padic_integer_inverse_le p (L := L) hbp)
      rw [← one_div, le_div_iff₀ hh, mul_comm]
      exact hi
    simpa only [b, Nat.cast_pow, Nat.cast_ofNat] using ht
  have one : ChartBound (K := L) (X : V → MvPolynomial V L) w 1 1 := by
    simpa using (ChartBound.scalar (X := (X : V → MvPolynomial V L)) (w := w) (1 : L))
  have power (i : I) (n : ℕ) :
      ChartBound (K := L) (X : V → MvPolynomial V L) w (X (e i) ^ n) (H ^ n) := by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact ih.mul ((ChartBound.gen (e i)).enlarge (hw i))
  have prod (m : I →₀ ℕ) (s : Finset I) :
      ChartBound (K := L) (X : V → MvPolynomial V L) w
        (∏ i ∈ s, X (e i) ^ m i) (∏ i ∈ s, H ^ m i) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact (power i _).mul ih
  have term (m : I →₀ ℕ) (hm : m ∈ (q u).support) :
      ChartBound (K := L) (X : V → MvPolynomial V L) w
        (MvPolynomial.map φ (rename e (monomial m ((q u).coeff m)))) ((2:ℝ)^bitsMax * H^D) := by
    simp only [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, rename_C, map_C,
      map_prod, map_pow, rename_X, map_X]
    have hc : ChartBound (K := L) (X : V → MvPolynomial V L) w
        (C (φ ((q u).coeff m))) ((2:ℝ)^bitsMax) :=
      (ChartBound.scalar (φ ((q u).coeff m))).enlarge (coeffBound m)
    apply (hc.mul (prod m m.support)).enlarge
    rw [Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH ((le_totalDegree hm).trans (hd u)))
      (by positivity)
  rw [(q u).as_sum, map_sum, map_sum]
  suffices ∀ s : Finset (I →₀ ℕ), s ⊆ (q u).support →
      ChartBound (K := L) (X : V → MvPolynomial V L) w
        (∑ m ∈ s, MvPolynomial.map φ (rename e (monomial m ((q u).coeff m))))
        ((2:ℝ)^bitsMax * H^D) from this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty]
    have hz : ChartBound (K := L) (X : V → MvPolynomial V L) w 0 0 := by
      simpa using (ChartBound.scalar (X := (X : V → MvPolynomial V L)) (w := w) (0 : L))
    exact hz.enlarge (by positivity)
  | @insert m s hm ih =>
    intro hs
    rw [Finset.sum_insert hm]
    exact ((term m (hs (Finset.mem_insert_self _ _))).add
      (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))).enlarge (le_of_eq (max_self _))
