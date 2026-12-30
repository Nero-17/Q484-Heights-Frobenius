import Q484.Local.DiscDouble
import Q484.Local.DiscFubini
import Q484.Local.DiscGauss
import Q484.Mixed.AbelianLayer
import Q484.Local.FlowBall
import Q484.Criterion.SpecializeEval
import Q484.Local.DiscExpansion
import U10FullTaylorFixedDisc
import U10FullTaylorDiscLayers
import U10FullTaylorDiscLayerEval

open Q484.Local Q484.PositiveSection Q484.Mixed MvPolynomial
open scoped Classical

theorem Q484.Local.u10FullTaylorDiscJoint :
open Q484.Local Q484.PositiveSection Q484.Mixed MvPolynomial in
open scoped Classical in
∀ {F L : Type} [Field F] [NontriviallyNormedField L] [CompleteSpace L] {n l : ℕ}
  (σ : F →+* L) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
  (x : F) (P : (Fin l → ℕ) → F) (J : ℕ) (j : Fin l → ℕ)
  (δ M : ℝ) (z : L) (dir : Fin n → L) (v : Fin n → L),
  (∑ i, j i) ≤ J → 0 < δ → δ ≤ 1 → 0 ≤ M →
  (∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
  ‖σ x‖ ≤ 1 → ‖z‖ < δ → ‖dir‖ ≤ 1 →
  (∀ i, v i = dir i * z) →
  (∀ k, ‖σ (P k)‖ * δ ^ (∑ i, k i) ≤ M) →
  let b := discExpansion h (σ x) v (σ ∘ P) j
  let A := abelianLayer b dir
  let value := fun t : L => ∑' k : Fin l → ℕ, σ (P k) *
    (discCollapse (t • dir) (∏ i, discAtIdentity h (σ x) v i ^ k i)).coeff
      (Finsupp.equivFunOnFinite.symm j)
  (∀ r : ℕ, ‖A r‖ * δ ^ r ≤ M / δ ^ (∑ i, j i)) ∧
  HasFPowerSeriesOnBall value (FormalMultilinearSeries.ofScalars L A) 0 (ENNReal.ofReal δ) ∧
  (∀ t : L, ‖t‖ < δ → HasSum (fun r : ℕ => A r * t ^ r) (value t)) ∧
  ∀ H : ℕ, eval v (MvPolynomial.map σ (zeroSpecialize (discJet h x H J P j))) =
    ∑ r ∈ Finset.range (H + 1), A r * z ^ r := by
  intro F L _ _ _ n l σ h x P J j δ M z dir v hj hd hd1 hm ultra hx hz hdir hv hp b A value
  have ev : v = z • dir := by
    funext i
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hsmall (t : L) (ht : ‖t‖ < δ) : ‖t • dir‖ < δ :=
    lt_of_le_of_lt ((norm_smul_le t dir).trans
      (mul_le_of_le_one_right (norm_nonneg t) hdir)) ht
  have hv1 (i : Fin n) : ‖v i‖ ≤ 1 := by
    have hnorm : ‖v‖ < δ := ev.symm ▸ hsmall z hz
    exact (norm_le_pi_norm v i).trans (hnorm.le.trans hd1)
  obtain ⟨hbound, hball, hsum⟩ := Q484.ChartPhysical.u10FullTaylorDiscLayers
    h (σ x) v dir (σ ∘ P) δ M hd hd1 hm ultra hx hv1 hdir hp j
  have eq (t : L) (ht : ‖t‖ < δ) :
      (∑' a : Fin n → ℕ, b a * ∏ i, (t * dir i) ^ a i) = value t := by
    obtain ⟨w, hw, hb⟩ := Q484.Local.u10FullTaylorFixedDisc
      h (σ x) v (σ ∘ P) j ultra hd hd1 hx hv1 hp (t • dir) (hsmall t ht)
    exact hb.tsum_eq.trans hw.tsum_eq.symm
  refine ⟨hbound, hball.congr ?_, ?_, ?_⟩
  · intro t ht
    apply eq t
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at ht
    exact (ENNReal.ofReal_lt_ofReal_iff hd).mp ht
  · intro t ht
    rw [← eq t ht]
    exact hsum t ht
  · intro H
    unfold A b
    rw [ev]
    exact Q484.Local.u10FullTaylorDiscLayerEval σ h x P H J j hj z dir
