import Q484.MixedSlots.ThreeGridExpansion
import Q484.Local.GeneratedRadius

open Q484.ChartPhysical Q484.PositiveSection Q484.Local MvPolynomial
open scoped Classical

theorem Q484.ChartPhysical.u10FullTaylorStepGauss :
open Q484.ChartPhysical Q484.PositiveSection Q484.Local MvPolynomial in
open scoped Classical in
∀ {K Vars ι : Type} [NormedField K] [CompleteSpace K]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
  [Fintype Vars] [Fintype ι] {m : ℕ}
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars)
  (w : Vars ⊕ ι → ℝ), (∀ j, 0 < w j) →
  (∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) →
  let D := zeroWordD (threeGridField B)
  let step := fun f : MvPolynomial (Vars ⊕ ι) K =>
    ∑ i : Fin m, x * X (Sum.inl (slot i)) * D i f
  ∃ M : ℝ, 0 ≤ M ∧
    (∀ j, ChartBound (K := K) X w (step (X j)) (w j * M)) ∧
    let δ := 1 / (M * (p : ℝ) + 1)
    0 < δ ∧
    ∀ (q : MvPolynomial (Vars ⊕ ι) K) (s : ℝ), ChartBound (K := K) X w q s →
    ∀ (ev : MvPolynomial (Vars ⊕ ι) K →ₐ[K] K), (∀ j, ‖ev (X j)‖ ≤ w j) →
    ∀ z : K, ‖z‖ < δ →
      Summable (fun n : ℕ => ev (step^[n] q) * (n.factorial : K)⁻¹ * z ^ n) ∧
      ∀ n : ℕ, ‖ev (step^[n] q) * (n.factorial : K)⁻¹‖ * δ ^ n ≤ s := by
  intro K Vars ι _ _ p _ _ _ _ m B x slot w hw ultra D step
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
    change step (f * g) = step f * g + f * step g
    unfold step
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨M, hM, hgen⟩ := generatedDerivativeBound (K := K)
    (X : Vars ⊕ ι → MvPolynomial (Vars ⊕ ι) K) w hw
    (fun f => ⟨f, by rw [aeval_X_left]; rfl⟩) T
  obtain ⟨hδ, hball⟩ := padicChartRadius p ultra X w T hc hl hM hgen
  refine ⟨M, hM, hgen, hδ, ?_⟩
  intro q s hq ev hev z hz
  exact hball ev hev q s hq z hz
