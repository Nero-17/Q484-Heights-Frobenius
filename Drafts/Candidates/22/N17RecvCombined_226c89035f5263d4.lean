import Q484.JointCrystal.Entry75JinLocalSlack

namespace Q484.HeightGrid
open Q484.Scales Filter

theorem entry75JinRecvCombined {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {α : ℝ} (ha : 0 < α) (u v : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (seq i)
      ∀ m recvHeight : ℝ, m ≤ (seq i : ℝ) * R^v →
        recvHeight + R^192 ≤ (seq i : ℝ) * R^u →
        m + recvHeight ≤ precision α (seq i) (deg i) := by
  filter_upwards [entry75JinLocalSlack scale 40 ha (le_refl (u + 1)),
    entry75JinLocalSlack scale 40 ha (le_refl (v + 1))] with i hu hv
  intro R m recvHeight hm hrecv
  have h₁ := hu.2
  have h₂ := hv.2
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have hnonneg : 0 ≤ R^192 := by positivity
  dsimp only [R] at hm hrecv hnonneg
  linarith

end Q484.HeightGrid
