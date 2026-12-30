import Q484.MixedSlots.ThreeGridExpansion
import Q484.Local.GeneratedRadius
import Q484.Local.TowerDerivative

open Q484.ChartPhysical Q484.PositiveSection Q484.Readout Q484.Local MvPolynomial
open scoped Classical
set_option maxHeartbeats 2800000
theorem Q484.ChartPhysical.u10FullTaylorMixedGauss :
open Q484.ChartPhysical Q484.PositiveSection Q484.Readout Q484.Local MvPolynomial in
open scoped Classical in
∀ {K Vars ι : Type} [NormedField K] [CompleteSpace K]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
  [Fintype Vars] [Fintype ι] {m d : ℕ}
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
  (x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars)
  (w : Vars ⊕ ι → ℝ), (∀ j, 0 < w j) →
  (∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) →
  let D := zeroWordD (threeGridField B)
  let step := fun f : MvPolynomial (Vars ⊕ ι) K =>
    ∑ i : Fin m, x * X (Sum.inl (slot i)) * D i f
  ∀ M : ℝ, 0 ≤ M →
    (∀ j, ChartBound (K := K) X w (step (X j)) (w j * M)) →
    ∃ N : ℝ, 1 ≤ N ∧
    ∀ (q : MvPolynomial (Vars ⊕ ι) K) (s : ℝ), ChartBound (K := K) X w q s →
    ∀ (ev : MvPolynomial (Vars ⊕ ι) K →ₐ[K] K), (∀ j, ‖ev (X j)‖ ≤ w j) →
    ∀ (n : ℕ) (j : Fin d → ℕ),
      ‖ev (nodeDerivativePolynomial (zeroWordD (threeGridField W))
        (C ((n.factorial : K)⁻¹) * step^[n] q) j)‖ *
        (1 / (M * (p : ℝ) + 1)) ^ n ≤ s * (N * (p : ℝ)) ^ (∑ i, j i) := by
  intro K Vars ι _ _ p _ _ _ _ m d B W x slot w hw ultra D step M hM hstep
  let T : MvPolynomial (Vars ⊕ ι) K →+ MvPolynomial (Vars ⊕ ι) K :=
    { toFun := step
      map_zero' := by simp [step]
      map_add' := by
        intro f g
        simp only [step, map_add, mul_add, Finset.sum_add_distrib] }
  have hc (a : K) : T (algebraMap K (MvPolynomial (Vars ⊕ ι) K) a) = 0 := by
    change step _ = 0
    unfold step
    apply Finset.sum_eq_zero
    intro i _
    rw [Derivation.map_algebraMap, mul_zero]
  have hl (f g : MvPolynomial (Vars ⊕ ι) K) :
      T (f * g) = T f * g + f * T g := by
    change step _ = step _ * g + f * step _
    unfold step
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  let E := zeroWordD (threeGridField W)
  choose b hb hd using fun i => generatedDerivativeBound (K := K)
    (X : Vars ⊕ ι → MvPolynomial (Vars ⊕ ι) K) w hw
    (fun f => ⟨f, by rw [aeval_X_left]; rfl⟩) (E i).toLinearMap.toAddMonoidHom
  let N := 1 + ∑ i, b i
  have hN : 1 ≤ N := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hb i)
  refine ⟨N, hN, ?_⟩
  intro q s hq ev hev n j
  have hs := chartBound_nonneg (fun i => (hw i).le) hq
  have hn : 0 ≤ N := zero_le_one.trans hN
  have hword (k : ℕ) (a : Fin k → Fin d) (f : MvPolynomial (Vars ⊕ ι) K)
      (r : ℝ) (hr : ChartBound (K := K) X w f r) :
      ChartBound (K := K) X w (wordDeriv (fun i => E i) a f) (r * N ^ k) := by
    induction k generalizing f r with
    | zero => simpa [wordDeriv] using hr
    | succ k ih =>
      rw [wordDeriv, pow_succ', ← mul_assoc]
      apply ih
      refine chartBound_deriv (E (a 0)).toLinearMap.toAddMonoidHom
        (fun c => (E (a 0)).map_algebraMap c) ?_ hn ?_ hr
      · intro u v
        change E (a 0) (u*v) = E (a 0) u * v + u * E (a 0) v
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm v]
      · intro i
        have le : b (a 0) ≤ N :=
          (Finset.single_le_sum (fun l _ => hb l) (Finset.mem_univ (a 0))).trans
            (le_add_of_nonneg_left zero_le_one)
        exact (hd (a 0) i).enlarge (mul_le_mul_of_nonneg_left le (hw i).le)
  have scalar (k : ℕ) : ChartBound (K := K) X w (C ((k.factorial : K)⁻¹)) ((p : ℝ)^k) :=
    (ChartBound.scalar (K := K) (X := X) (w := w) ((k.factorial : K)⁻¹)).enlarge
      (local_inverse_factorial_le p K k)
  have hq' : ChartBound (K := K) X w (C ((n.factorial : K)⁻¹) * step^[n] q)
      ((p : ℝ)^n * (s * M^n)) :=
    (scalar n).mul (chartBound_iterate T hc hl hM hstep hq n)
  let k := ∑ i, j i
  let R := (p : ℝ)^k * (((p : ℝ)^n * (s * M^n)) * N^k)
  have hR : 0 ≤ R := by unfold R; positivity
  have hsum : ChartBound (K := K) X w (nodeDerivativePolynomial E
      (C ((n.factorial : K)⁻¹) * step^[n] q) j) R := by
    unfold nodeDerivativePolynomial wordCoefficient
    have hz : ChartBound (K := K) (R := MvPolynomial (Vars ⊕ ι) K) X w 0 R := by
      have hzero : ChartBound (K := K) (R := MvPolynomial (Vars ⊕ ι) K) X w 0 0 := by
        simpa using (ChartBound.scalar (K := K) (R := MvPolynomial (Vars ⊕ ι) K) (X := X) (w := w) (0 : K))
      exact hzero.enlarge hR
    generalize (Finset.univ : Finset (Fin (∑ i, j i) → Fin d)) = S
    induction S using Finset.induction_on with
    | empty => simpa using hz
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      apply ChartBound.enlarge (t := R) (s := max R R) _ (max_le le_rfl le_rfl)
      refine ChartBound.add ?_ ih
      split
      · exact (scalar k).mul (hword k a _ _ hq')
      · exact hz
  have hp : 0 ≤ (p : ℝ) := by positivity
  have hr : M * (p : ℝ) * (1 / (M * (p : ℝ) + 1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_right zero_le_one
  refine (mul_le_mul_of_nonneg_right (chartBound_eval ultra ev hev hsum)
    (show 0 ≤ (1 / (M * (p : ℝ) + 1))^n by positivity)).trans ?_
  change R * _ ≤ s * (N * (p : ℝ)) ^ k
  calc
    _ = s * (N * (p : ℝ)) ^ k * (M * (p : ℝ) * (1 / (M * (p : ℝ) + 1))) ^ n := by
      unfold R
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hr)
