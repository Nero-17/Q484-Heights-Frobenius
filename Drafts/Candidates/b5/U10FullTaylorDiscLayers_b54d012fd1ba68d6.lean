import Q484.Local.DiscGauss
import Q484.Mixed.AbelianLayer
import Q484.Local.FlowBall

open Q484.Local Q484.Mixed
open scoped Classical

theorem Q484.ChartPhysical.u10FullTaylorDiscLayers :
open Q484.Local Q484.Mixed in
open scoped Classical in
∀ {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
  {m d : ℕ} (h : Fin d ≃ Unit ⊕ (Option (Fin m) × Fin m))
  (x : L) (v dir : Fin m → L) (P : (Fin d → ℕ) → L)
  (δ M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ M →
  (∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
  ‖x‖ ≤ 1 → (∀ i, ‖v i‖ ≤ 1) → ‖dir‖ ≤ 1 →
  (∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M) →
  ∀ j : Fin d → ℕ,
  let b := discExpansion h x v P j
  let A := abelianLayer b dir
  (∀ n : ℕ, ‖A n‖ * δ ^ n ≤ M / δ ^ (∑ i, j i)) ∧
  HasFPowerSeriesOnBall
    (fun t : L => ∑' a : Fin m → ℕ, b a * ∏ i, (t * dir i) ^ a i)
    (FormalMultilinearSeries.ofScalars L A) 0 (ENNReal.ofReal δ) ∧
  ∀ t : L, ‖t‖ < δ →
    HasSum (fun n : ℕ => A n * t ^ n)
      (∑' a : Fin m → ℕ, b a * ∏ i, (t * dir i) ^ a i) := by
  intro L _ _ m d h x v dir P δ M hd hd1 hm ultra hx hv hdir hp j b A
  have hb : ∀ a, ‖b a‖ * δ ^ (∑ i, a i) ≤ M / δ ^ (∑ i, j i) :=
    discGauss h x v P j ultra hx hv hm hd hd1 hp
  have bound (n : ℕ) : ‖A n‖ * δ ^ n ≤ M / δ ^ (∑ i, j i) := by
    letI := degreeFiberFintype m n
    change ‖abelianLayer b dir n‖ * δ ^ n ≤ _
    unfold abelianLayer
    rw [tsum_fintype, ← le_div_iff₀ (by positivity)]
    apply receiving_sum ultra _ (by positivity)
    intro a
    rw [le_div_iff₀ (by positivity), norm_mul]
    have hu : ‖∏ i, dir i ^ a.val i‖ ≤ 1 := by
      rw [norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm dir i).trans hdir)
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hu)
      (pow_nonneg hd.le n)).trans ?_
    simpa only [show (∑ i, a.val i) = n from a.property] using hb a.val
  have series (t : L) (ht : ‖t‖ < δ) :
      HasSum (fun n : ℕ => A n * t ^ n)
        (∑' a : Fin m → ℕ, b a * ∏ i, (t * dir i) ^ a i) := by
    have hz : ‖t • dir‖ < δ := by
      rw [norm_smul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hdir) ht
    have hs := Q484.AddGauss.summable_norm_series b hd hb (t • dir) hz
    refine (abelianLayer_hasSum b (t • dir) hs rfl).congr_fun ?_
    intro n
    symm
    change abelianLayer b (t • dir) n = abelianLayer b dir n * t ^ n
    unfold abelianLayer
    rw [← tsum_mul_right]
    apply tsum_congr
    intro a
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, show (∑ i, a.val i) = n from a.property]
    ring
  refine ⟨bound, (flowBall A hd bound).congr ?_, series⟩
  intro t ht
  rw [Metric.mem_eball, edist_dist, dist_zero_right] at ht
  exact (series t ((ENNReal.ofReal_lt_ofReal_iff hd).mp ht)).tsum_eq
