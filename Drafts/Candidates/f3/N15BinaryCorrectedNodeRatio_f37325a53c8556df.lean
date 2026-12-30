import Q484.MovingCompare.OrbitCorrectedRank29
import Q484.Scales.CoordinateRatio

namespace Q484.Quant
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Q484.Scales Q484.MovingCompare Filter

theorem n15BinaryCorrectedNodeRatio :
∀ {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) (model : ℝ) (c : ℕ),
  ∀ᶠ i in atTop,
    let N := (m i)^k
    let s := gridS k (m i)
    let x := gridY (m i)
    ∀ {X Y K : Type} [Fintype X] [DecidableEq X] [Nonempty Y] [Field K]
      {H : ℕ} (e : X ≃ Fin H × Y) (hH : 0 < H)
      (r : ℕ) (corr : Matrix X X K),
      let d := (Fintype.card X : ℝ)
      let ρ := d / smoothR (m i)^10
      let r₂ := r + (1 - corr).rank
      (r : ℝ) * smoothR (m i)^19 ≤ d * model →
      ((1 - corr).rank : ℝ) * smoothR (m i)^29 ≤ d * (8 * (c : ℝ)) →
      0 < Fintype.card X ∧ (r₂ : ℝ) / d ≤ (smoothR (m i)^18)⁻¹ ∧
      (((2^(s-1)*⌊x^3/2⌋₊:ℕ):ℝ) + k*((2:ℝ)^k*(k*(m i:ℝ)))) / N +
        k*(3*(2:ℝ)^k)*((r₂:ℝ)/d) ≤ ρ/d := by
  intro m D scale k hk model c
  filter_upwards [eventual_corrected_rank29 scale model (8 * (c : ℝ)),
    scale.coordinate_ratio_grid hk] with i hcorr hgrid
  intro N s x X Y K _ _ hY _ H e hH r corr d ρ r₂ hr ha
  have hX : 0 < Fintype.card X := Fintype.card_pos_iff.mpr
    ⟨e.symm (⟨0, hH⟩, Classical.choice hY)⟩
  have budget := hcorr r (1 - corr).rank (Fintype.card X) hX hr ha
  exact ⟨hX, budget, hgrid r₂ (Fintype.card X) hX budget⟩

end Q484.Quant
