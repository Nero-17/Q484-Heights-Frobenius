import H17LongInput
import H143LongBridge
import Q484.HeightFull.HValueCommonLaw
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk

theorem hp143InitialOpenDisk {K : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] {ι : Type} (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A T : PowerSeries K) (a₁ b₂ : K)
    (hA : constantCoeff A = 1) (ha : ∀ n, ‖coeff n A‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 A = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (g : K) (x y b u v : ι → K)
    (hx : ∀ i, ‖x i‖ ≤ (p : ℝ)^3)
    (hy : ∀ i, ‖y i‖ ≤ ((p : ℝ)^3)^2)
    (hb : ∀ i, ‖b i‖ ≤ (p : ℝ)^3) (hg : ‖g / 2‖ ≤ ((p : ℝ)^3)^3)
    (hu : ∀ i, ‖u i‖ ≤ ((p : ℝ)^6)⁻¹) (hv : ∀ i, ‖v i‖ ≤ ((p : ℝ)^6)⁻¹) :
    let U := longX A T b₂
    let W := scalarSeries U
    let E := fun i => hp145Translated g (initialX (x i) (y i) (b i) g)
      (initialY (x i) (y i) (b i) g) (initialB (x i) (y i) (b i) g) (u i) (v i)
    W * (X * sigmaSeries U) = X * sSeries U ∧
    (∀ Y : PowerSeries K, Y * (X * sigmaSeries U) = X * sSeries U → Y = W) ∧
    ∀ i, ∀ q : K, ‖q‖ < ((p : ℝ)^5)⁻¹ →
      Summable (fun n : ℕ => ‖coeff n (W * E i) * q ^ n‖) ∧
      Summable (fun n : ℕ => ‖coeff n (W * E i)⁻¹ * q ^ n‖) ∧
      hValue (W * E i)⁻¹ q * hValue (W * E i) q = 1 ∧
      hValue (W * E i)⁻¹ q = (hValue (W * E i) q)⁻¹ ∧
      hValue (W * E i) q ≠ 0 ∧ hValue (W * E i)⁻¹ q ≠ 0 := by
  have hs (i : ι) := initial_spec (x i) (y i) (b i) g
  refine hp143LongOpenDisk p A T a₁ b₂ hA ha ht ha₁ ht₁ hb₂ g
    (fun i => initialX (x i) (y i) (b i) g)
    (fun i => initialY (x i) (y i) (b i) g)
    (fun i => initialB (x i) (y i) (b i) g)
    u v (fun i => (hs i).1) ?_ ?_ ?_ hg hu hv
  · intro i
    rw [(hs i).2.1]
    exact hx i
  · intro i
    rw [(hs i).2.2.1]
    exact hy i
  · intro i
    rw [(hs i).2.2.2]
    exact hb i

end Q484.Native1421

namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
set_option maxHeartbeats 2400000

theorem hp17InitialModel {K : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (D : WeierstrassCurve K)
    (h1 : ‖D.a₁‖ ≤ 1) (h2 : ‖D.a₂‖ ≤ 1) (h3 : ‖D.a₃‖ ≤ 1)
    (h4 : ‖D.a₄‖ ≤ 1) (h6 : ‖D.a₆‖ ≤ 1) :
    let g := 2 * (6 * (D.b₂ / 12)^2 - D.b₄)
    ∃ W T : PowerSeries K, LongWEquation D W ∧
      InfinityChart D (X^3 * W) ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField D W) ∧
      ∀ (ι : Type) (x y b u v : ι → K),
      (∀ i, ‖x i‖ ≤ (p : ℝ)^3) →
      (∀ i, ‖y i‖ ≤ ((p : ℝ)^3)^2) →
      (∀ i, ‖b i‖ ≤ (p : ℝ)^3) →
      (∀ i, ‖u i‖ ≤ ((p : ℝ)^6)⁻¹) →
      (∀ i, ‖v i‖ ≤ ((p : ℝ)^6)⁻¹) →
      let U := longX W⁻¹ T D.b₂
      let S := scalarSeries U
      let E := fun i => hp145Translated g (initialX (x i) (y i) (b i) g)
        (initialY (x i) (y i) (b i) g) (initialB (x i) (y i) (b i) g) (u i) (v i)
      S * (X * sigmaSeries U) = X * sSeries U ∧
      (∀ Y : PowerSeries K, Y * (X * sigmaSeries U) = X * sSeries U → Y = S) ∧
      ∀ i, ∀ q : K, ‖q‖ < ((p : ℝ)^5)⁻¹ →
        Summable (fun n : ℕ => ‖coeff n (S * E i) * q ^ n‖) ∧
        Summable (fun n : ℕ => ‖coeff n (S * E i)⁻¹ * q ^ n‖) ∧
        hValue (S * E i)⁻¹ q * hValue (S * E i) q = 1 ∧
        hValue (S * E i)⁻¹ q = (hValue (S * E i) q)⁻¹ ∧
        hValue (S * E i) q ≠ 0 ∧ hValue (S * E i)⁻¹ q ≠ 0 := by
  intro g
  obtain ⟨W,T,hw,hc,hflow,hopen⟩ := hp17LongModel p D h1 h2 h3 h4 h6
  refine ⟨W,T,hw,hc,hflow,?_⟩
  intro ι x y b u v hx hy hb hu hv
  have hs (i : ι) := initial_spec (x i) (y i) (b i) g
  refine hopen ι (fun i => initialX (x i) (y i) (b i) g)
    (fun i => initialY (x i) (y i) (b i) g)
    (fun i => initialB (x i) (y i) (b i) g)
    u v (fun i => (hs i).1) ?_ ?_ ?_ hu hv
  · intro i
    rw [(hs i).2.1]
    exact hx i
  · intro i
    rw [(hs i).2.2.1]
    exact hy i
  · intro i
    rw [(hs i).2.2.2]
    exact hb i

end Q484.Native1421
