import H140ScalarBridge
import H17JetBound
import H143Bridge
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000

theorem hp143LongOpenDisk {ι : Type*} (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (g : K) (F G H : ι → ℕ → K) (u v : ι → K)
    (jet : ∀ i, HJet (F i) (G i) (H i) g)
    (hx : ∀ i, ‖F i 0‖ ≤ (p : ℝ)^3)
    (hy : ∀ i, ‖G i 0‖ ≤ ((p : ℝ)^3)^2)
    (hb : ∀ i, ‖H i 0‖ ≤ (p : ℝ)^3) (hg : ‖g / 2‖ ≤ ((p : ℝ)^3)^3)
    (hu : ∀ i, ‖u i‖ ≤ ((p : ℝ)^6)⁻¹) (hv : ∀ i, ‖v i‖ ≤ ((p : ℝ)^6)⁻¹) :
    let U := longX A T b₂
    let W := scalarSeries U
    let E := fun i => hp145Translated g (F i) (G i) (H i) (u i) (v i)
    W * (X * sigmaSeries U) = X * sSeries U ∧
    (∀ Y : PowerSeries K, Y * (X * sigmaSeries U) = X * sSeries U → Y = W) ∧
    ∀ i, ∀ q : K, ‖q‖ < ((p : ℝ)^5)⁻¹ →
      Summable (fun n : ℕ => ‖coeff n (W * E i) * q ^ n‖) ∧
      Summable (fun n : ℕ => ‖coeff n (W * E i)⁻¹ * q ^ n‖) ∧
      hValue (W * E i)⁻¹ q * hValue (W * E i) q = 1 ∧
      hValue (W * E i)⁻¹ q = (hValue (W * E i) q)⁻¹ ∧
      hValue (W * E i) q ≠ 0 ∧ hValue (W * E i)⁻¹ q ≠ 0 := by
  intro U W E
  obtain ⟨hU, _, eq, _, bp, bs, _⟩ := hp140LongBounds p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h3 : 0 ≤ (p : ℝ)^3 := by positivity
  have qtn := hp144TrueQuotient U hU h3 bp.2 bs.2
  change hp140UnitScalar U = W at eq
  have param := hp144Param_eq_sSeries U hU
  have sigEq := hp144Sigma_eq_sigmaSeries U
  have q1 := qtn.1
  have q2 := qtn.2.1
  rw [eq, param, sigEq] at q1 q2
  refine ⟨q1, q2, ?_⟩
  obtain ⟨r, _, hr, disk⟩ := hp143CommonOpenDisk p U hU g F G H u v jet hx hy hb hg hu hv
    ((p : ℝ)^3) ((p : ℝ)^5) h3 bp.2 bs.2
    (fun i n => hp145JetBound p (jet i) (hx i) (hy i) (hb i) hg (hu i) (hv i) n)
  rw [max_eq_right (pow_le_pow_right₀ hp (by decide : 3 ≤ 5)),
    max_eq_right (one_le_pow₀ hp)] at hr
  rw [eq, hr] at disk
  exact disk
end
end Q484.Native1421
