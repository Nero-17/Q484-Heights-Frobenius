import H143LongBridge
import Q484.HeightDisk.WeierstrassFrame
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 2400000

theorem hp17LongModel (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (D : WeierstrassCurve K)
    (h1 : ‖D.a₁‖ ≤ 1) (h2 : ‖D.a₂‖ ≤ 1) (h3 : ‖D.a₃‖ ≤ 1)
    (h4 : ‖D.a₄‖ ≤ 1) (h6 : ‖D.a₆‖ ≤ 1) :
    let g := 2 * (6 * (D.b₂ / 12)^2 - D.b₄)
    ∃ W T : PowerSeries K, LongWEquation D W ∧
      InfinityChart D (X^3 * W) ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField D W) ∧
      ∀ (ι : Type*) (F G H : ι → ℕ → K) (u v : ι → K),
      (∀ i, HJet (F i) (G i) (H i) g) →
      (∀ i, ‖F i 0‖ ≤ (p : ℝ)^3) →
      (∀ i, ‖G i 0‖ ≤ ((p : ℝ)^3)^2) →
      (∀ i, ‖H i 0‖ ≤ (p : ℝ)^3) →
      (∀ i, ‖u i‖ ≤ ((p : ℝ)^6)⁻¹) →
      (∀ i, ‖v i‖ ≤ ((p : ℝ)^6)⁻¹) →
      let U := longX W⁻¹ T D.b₂
      let S := scalarSeries U
      let E := fun i => hp145Translated g (F i) (G i) (H i) (u i) (v i)
      S * (X * sigmaSeries U) = X * sSeries U ∧
      (∀ Y : PowerSeries K, Y * (X * sigmaSeries U) = X * sSeries U → Y = S) ∧
      ∀ i, ∀ q : K, ‖q‖ < ((p : ℝ)^5)⁻¹ →
        Summable (fun n : ℕ => ‖coeff n (S * E i) * q ^ n‖) ∧
        Summable (fun n : ℕ => ‖coeff n (S * E i)⁻¹ * q ^ n‖) ∧
        hValue (S * E i)⁻¹ q * hValue (S * E i) q = 1 ∧
        hValue (S * E i)⁻¹ q = (hValue (S * E i) q)⁻¹ ∧
        hValue (S * E i) q ≠ 0 ∧ hValue (S * E i)⁻¹ q ≠ 0 := by
  intro g
  obtain ⟨W, T, hw, hc, hflow, _⟩ := weierstrassFrame p D h1 h2 h3 h4 h6
  obtain ⟨ha0, ha, ht, ha1, ht1, hb2, hb4⟩ :=
    modelCoefficients p D W T h1 h2 h3 h4 h6 hw hflow
  have hg := norm_g₂_long p D.b₂ D.b₄ g hb2 hb4 (by unfold g; ring)
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hg3 : ‖g / 2‖ ≤ ((p : ℝ)^3)^3 :=
    hg.trans (le_self_pow₀ (one_le_pow₀ hp) (by decide : (3 : ℕ) ≠ 0))
  refine ⟨W, T, hw, hc, hflow, ?_⟩
  intro ι F G H u v jet hx hy hb hu hv
  exact hp143LongOpenDisk p W⁻¹ T D.a₁ D.b₂ ha0 ha ht ha1 ht1 hb2
    g F G H u v jet hx hy hb hg3 hu hv
end
end Q484.Native1421
