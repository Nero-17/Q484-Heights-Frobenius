import H140ScalarBridge
import H144145Bridge
import Q484.HeightFull.HValueReceiveLaw

namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem hp17FormalShiftReceive {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (H : I → PowerSeries K) (S A B : PowerSeries K)
    (W T : PowerSeries L) (a₁ b₂ : L)
    (hW : constantCoeff W = 1) (hw : ∀ n, ‖coeff n W‖ ≤ 1)
    (ht : UnitBound (p:ℝ) T) (ha₁ : coeff 1 W = -a₁)
    (ht₁ : coeff 1 T = -a₁ / 2) (hb₂ : ‖b₂‖ ≤ 1)
    (x y b : I → ℕ → L) (g₂ : L) (u v : I → L) (q : L)
    (jet : ∀ i, HJet (x i) (y i) (b i) g₂)
    (hx : ∀ i, ‖x i 0‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖y i 0‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^2) (hg : ‖g₂ / 2‖ ≤ (p:ℝ)^3)
    (hu : ∀ i, ‖u i‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ∀ i, ‖v i‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hS : PowerSeries.map g S = sSeries (longX W T b₂))
    (hA : PowerSeries.map g A = longX W T b₂)
    (hB : PowerSeries.map g B = C (-2) * ySeries (longX W T b₂))
    (hH : ∀ i, PowerSeries.map g (H i) = hp140UnitScalar (longX W T b₂) *
      hp145Translated g₂ (x i) (y i) (b i) (u i) (v i)) :
    let F := longX W T b₂
    let V := fun i => hValue (hp140UnitScalar F *
      hp145Translated g₂ (x i) (y i) (b i) (u i) (v i)) q
    ReceiveLaw f g H S A B V (q * hValue (sSeries F) q)
      (hValue F q / q^2) ((-2) * hValue (ySeries F) q / q^3) p := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have h23 : (p : ℝ)^2 ≤ (p : ℝ)^3 := pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3)
  have h26 : (p : ℝ)^2 ≤ ((p : ℝ)^3)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp1 (by decide : 2 ≤ 3 * 2)
  have h39 : (p : ℝ)^3 ≤ ((p : ℝ)^3)^3 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp1 (by decide : 3 ≤ 3 * 3)
  have scalar := (hp140LongBounds p W T a₁ b₂ hW hw ht ha₁ ht₁ hb₂).2.2.1
  have matchH (i : I) :
      hp140UnitScalar (longX W T b₂) * hp145Translated g₂ (x i) (y i) (b i) (u i) (v i) =
      scalarSeries (longX W T b₂) *
        hExpSeries (hJetKernel (jetShift (x i) (u i)) (jetShiftB (b i) (u i) (v i) 0)) := by
    have he := (n17HPTranslatedMatch p (jet i) ((hx i).trans h23) ((hy i).trans h26)
      ((hb i).trans h23) (hg.trans h39) (hu i) (hv i)).2.2
    exact congrArg₂ (· * ·) scalar he
  have law := receive_H_law p f g H S A B W T a₁ b₂ hW hw ht ha₁ ht₁ hb₂
    x y b g₂ u v q jet hx hy hb hg hu hv hq hn hS hA hB (fun i => (hH i).trans (matchH i))
  dsimp only at law ⊢
  have hvEq := funext (fun i => congrArg (fun R => hValue R q) (matchH i))
  rw [hvEq]
  exact law

end Q484.Native1421
