import Q484.Upper.PhysicalWindowPoly
import Q484.Quant.PaperPrecision
import N15BinaryMovingPaper

namespace Q484.Quant
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Q484.Upper Q484.Scales Filter

theorem n15BinaryPhysicalWindows :
∀ {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K}
    (x : QuantitativeInput r u E z)
    (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ))
    {A C β L : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : ScaleBound b u C)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {k : ℕ} (hk₀ : 0 < k) {a c e : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (he : 2 ≤ e)
    {j m : ℕ → ℕ} (hs : ∀ᶠ n in atTop, j n < u ∧
      powerLevel C (x.powerStage A n (u-1)) (j n) ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u-1)) (j n)),
    let y := fun n => x.powerStage A n (j n)
    let D := fun n => y n ^ ((⌊Real.log 2 * y n ^ β / Real.log (y n)⌋₊ : ℝ) / L)
    ∀ᶠ n in atTop,
      let U := auxU k (m n)
      let W := (m n : ℝ) * smoothR (m n) ^ c
      PhysicalWindow U (m n) ⌈D n⌉₊ a W ((m n : ℝ) * smoothR (m n) ^ (c + 1)) ∧
      PhysicalWindow U (m n) ⌈D n⌉₊ a W ((m n : ℝ) ^ e) ∧
      40 * precision ((1 + x.θ / 2) * a / 2) (m n) ⌈D n⌉₊ ≤
        30 * ((m n : ℝ) * D n ^ ((1 + x.θ) * a)) := by
  intro ι K _ _ _ _ r u E z x hk A C β L b hA hb hC hβ hβ' hl k hk₀ a c e ha hc he j m hs y D
  have h := n15BinaryMovingPaper x hk hA hb hC hβ hβ' hl (j := j) (m := m) hs
  filter_upwards [physicalWindow h.1 hk₀ ha hc, physicalWindowPoly h.1 hk₀ ha hc he,
    (paper_precision_slack h.2 ha x.ht).2] with n hw hp ht
  exact ⟨hw, hp, ht (m n)⟩

end Q484.Quant
