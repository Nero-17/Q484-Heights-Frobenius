import Q484.MixedSlots.ThreeGridExpansion
import Q484.Local.GeneratedRadius
import Q484.Local.ChartHom
import Q484.Local.FlowBall

open Q484.ChartPhysical Q484.PositiveSection Q484.Local MvPolynomial
open scoped Classical
set_option maxHeartbeats 2400000

theorem Q484.ChartPhysical.u10FullTaylorStepPoint :
open Q484.ChartPhysical Q484.PositiveSection Q484.Local MvPolynomial in
open scoped Classical in
∀ {K Vars ι : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
  [Fintype Vars] [Fintype ι] {m : ℕ}
  (B : Fin m → ι → MvPolynomial (Vars ⊕ ι) K)
  (x : MvPolynomial (Vars ⊕ ι) K) (slot : Fin m → Vars)
  (w : Vars ⊕ ι → ℝ) (M : ℝ), 0 ≤ M →
  (∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) →
  let D := zeroWordD (threeGridField B)
  let step := fun f : MvPolynomial (Vars ⊕ ι) K =>
    ∑ i : Fin m, x * X (Sum.inl (slot i)) * D i f
  (∀ j, ChartBound (K := K) X w (step (X j)) (w j * M)) →
  let δ := 1 / (M * (p : ℝ) + 1)
  ∀ (ev : MvPolynomial (Vars ⊕ ι) K →ₐ[K] K), (∀ j, ‖ev (X j)‖ ≤ w j) →
  let A := fun (q : MvPolynomial (Vars ⊕ ι) K) (n : ℕ) =>
    ev (step^[n] q) * (n.factorial : K)⁻¹
  let coord := fun (z : K) (i : Vars ⊕ ι) => ∑' n : ℕ, A (X i) n * z ^ n
  ∀ q : MvPolynomial (Vars ⊕ ι) K,
    HasFPowerSeriesOnBall (fun z => aeval (coord z) q)
      (FormalMultilinearSeries.ofScalars K (A q)) 0 (ENNReal.ofReal δ) ∧
    ∀ z : K, ‖z‖ < δ → ∀ b : Vars ⊕ ι → K, (∀ i, coord z i = b i) →
      HasSum (fun n : ℕ => A q n * z ^ n) (aeval b q) := by
  intro K Vars ι _ _ _ p _ _ _ _ m B x slot w M hM ultra D step hgen δ ev hev A coord q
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
  have gen (f : MvPolynomial (Vars ⊕ ι) K) : ∃ s : ℝ, ChartBound (K := K) X w f s := by
    have h := generatedChartBound (X : Vars ⊕ ι → MvPolynomial (Vars ⊕ ι) K) w f
    rw [aeval_X_left] at h
    exact h
  obtain ⟨hδ, bound⟩ := padicChartRadius p ultra X w T hc hl hM hgen
  have hg (f : MvPolynomial (Vars ⊕ ι) K) :
      ∃ s : ℝ, ∀ n : ℕ, ‖A f n‖ * δ ^ n ≤ s := by
    obtain ⟨s, hs⟩ := gen f
    exact ⟨s, (bound ev hev f s hs 0 (by simpa using hδ)).2⟩
  have hs (z : K) (hz : ‖z‖ < δ) (f : MvPolynomial (Vars ⊕ ι) K) :
      Summable (fun n : ℕ => ‖A f n * z ^ n‖) := by
    obtain ⟨s, h⟩ := hg f
    exact chartAbsolute (A f) z hz h
  have point (z : K) (hz : ‖z‖ < δ) :
      (∑' n : ℕ, A q n * z ^ n) = aeval (coord z) q := by
    let E := chartHom T hc hl ev z (hs z hz)
    have hE : E = aeval (coord z) := by
      ext i
      rw [aeval_X]
      rfl
    exact DFunLike.congr_fun hE q
  obtain ⟨s, h⟩ := hg q
  constructor
  · refine (flowBall (A q) hδ h).congr ?_
    intro z hz
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hz
    exact point z ((ENNReal.ofReal_lt_ofReal_iff hδ).mp hz)
  · intro z hz b hb
    rw [← funext hb, ← point z hz]
    exact (hs z hz q).of_norm.hasSum
