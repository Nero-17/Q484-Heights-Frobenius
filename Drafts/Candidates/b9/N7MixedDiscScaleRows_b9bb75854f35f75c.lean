import Q484.QuantFull.MixedActualBox
import Q484.QuantFull.EventualSourceControls
import Q484.JointCrystal.PairDiscRadiusN7
namespace Q484.QuantTheta
open Filter Q484.QuantTheta Q484.ChartPhysical Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut Q484.Main Q484.Readout Q484.Stopping Q484.Scales Q484.CompareFull
open scoped Classical
set_option maxHeartbeats 3500000
theorem n7MixedDiscScaleRows :
∀ {m aux : ℕ → ℕ} (h : PaperScale m aux) {l : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (ιe : Fin l ≃ Letter U) (V : Matrix (Fin l) (Fin l) ℂ) (B : ℝ) (b d power : ℕ),
  ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let N := m j ^ power
    let η := (R ^ b)⁻¹
    let M := ⌈(m j : ℝ) * R ^ ((d + 1 : ℕ) : ℝ)⌉₊
    let r := 2 * η / (M : ℝ)
    B ≤ (M : ℝ) ∧ 0 < r ∧ r < 4 * η / (M : ℝ) ∧
    ∀ [NeZero N] (π : Equiv.Perm (FullGrid U N)) (bad : Finset (FullGrid U N))
      (S : Set (Fin l → ℝ)),
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid U N) →
      (∀ y ∉ bad, 3 * (8 * η) ≤ Metric.infDist (gridPoint (fullGridEquiv _ N y ∘ ιe)) Sᶜ) →
      let transport := (mixedOrder ιe N).trans π
      let skipped := bad.map transport.symm.toEmbedding
      skipped.card = bad.card ∧
      (∀ J : ℕ, (Fintype.card (JetIndex l J) * skipped.card) * ⌊R⌋₊ ^ 40 ≤
        Fintype.card (JetIndex l J × Multiplicative (Fin l → ZMod N))) ∧
      ∀ x ∉ skipped,
        let center := gridPoint (fullGridEquiv _ N (transport x) ∘ ιe)
        center ∈ S ∧ 3 * (8 * η) ≤ Metric.infDist center Sᶜ ∧
        ∀ ξ : Fin l → ℂ, ‖ξ‖ ≤ r →
          (fun i => (center i : ℂ)) + ∑ i, ξ i • symbolDirections V i ∈
            Metric.closedBall (fun i => (center i : ℂ)) (1 / R^(b+1)) := by
  intro m aux h l U _ _ ιe V B b d power
  have hm : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.m_top
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop B),
    hm.eventually (eventually_ge_atTop (2 * ∑ i, ‖symbolDirections V i‖)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j hm1 hB hV hR
  intro R N η M r
  have hR1 : 1 ≤ R := hR
  have hRp : 0 < R := zero_lt_one.trans_le hR1
  have hη : 0 < η := by unfold η; positivity
  have hMR : (m j : ℝ) * R ≤ (M : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 (by omega)) (Nat.cast_nonneg _)
  have hM : (m j : ℝ) ≤ (M : ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hR1).trans hMR
  have hMp : 0 < (M : ℝ) := zero_lt_one.trans_le (hm1.trans hM)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨hB.trans hM, hr, div_lt_div_of_pos_right (by linarith) hMp, ?_⟩
  intro inst π bad S hbad hdist transport skipped
  have hcard : skipped.card = bad.card := Finset.card_map
  refine ⟨hcard, ?_, ?_⟩
  · intro J
    rw [hcard, mul_assoc, Fintype.card_prod, Fintype.card_congr transport]
    exact Nat.mul_le_mul_left _ hbad
  intro x hx center
  have hgood : transport x ∉ bad := by
    intro hmem
    exact hx (Finset.mem_map.mpr ⟨transport x, hmem, transport.symm_apply_apply x⟩)
  have hd : 3 * (8 * η) ≤ Metric.infDist center Sᶜ := hdist _ hgood
  refine ⟨?_, hd, ?_⟩
  · by_contra hn
    rw [Metric.infDist_zero_of_mem (show center ∈ Sᶜ from hn)] at hd
    linarith
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  calc
    _ ≤ ∑ i, ‖ξ i • symbolDirections V i‖ := norm_sum_le _ _
    _ ≤ ∑ i, r * ‖symbolDirections V i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm ξ i).trans hξ) (norm_nonneg _)
    _ = r * ∑ i, ‖symbolDirections V i‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ η / R := by
      unfold r
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hMp hRp]
      calc
        _ = η * ((2 * ∑ i, ‖symbolDirections V i‖) * R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hV hRp.le).trans hMR) hη.le
    _ = 1 / R ^ (b + 1) := by unfold η; rw [pow_succ, ← div_div, one_div]
end Q484.QuantTheta
