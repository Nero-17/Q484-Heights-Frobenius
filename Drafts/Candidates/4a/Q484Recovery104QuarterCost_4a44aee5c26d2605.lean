import Q484.Smooth.Relative

namespace Q484.Compression

theorem recovery104QuarterCost (U : ℕ) (endpoint propagation shift : ℝ)
    (he : endpoint ≤ 1 / (2 : ℝ)^(U^400+U+2))
    (hp : propagation ≤ 1 / (2 : ℝ)^(U^400+U+2))
    (hs : shift ≤ 1 / (2 : ℝ)^(U^400+U+2)) :
    endpoint + (propagation + shift) ≤ 3 / (2 : ℝ)^(U^400+U+2) := by
  refine (add_le_add he (add_le_add hp hs)).trans_eq ?_
  rw [← add_div, ← add_div]
  norm_num

theorem recovery104StationQuarter {X : Type} [Fintype X]
    (s m U V : ℕ) (M δ R cap eo ei ε : ℝ)
    (hM : 1 ≤ M) (hd : 0 ≤ δ) (hR : 0 ≤ R) (he : 0 ≤ ε)
    (hcap : 0 ≤ cap) (ho : 0 ≤ eo) (hi : 0 ≤ ei) :
    let stationError := 2 * ((Fintype.card X : ℝ)^(m*s) * (m*s + 1 : ℕ) * M^(m*s) * δ)
    let endpoint := (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (eo * cap) * (R + ei)) +
      (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (R * cap) * ei)
    let propagation := (Fintype.card X : ℝ) *
      ((Fintype.card X : ℝ) * (R * stationError) * R)
    let shift := (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      (m*s+1 : ℕ) * R^(m*s)) * ε
    endpoint ≤ 1 / (2 : ℝ)^(U^400+U+2) →
    propagation ≤ 1 / (2 : ℝ)^(U^400+U+2) →
    shift ≤ 1 / (2 : ℝ)^(U^400+U+2) →
    0 ≤ endpoint + (propagation + (shift + 1 / (2 : ℝ)^(V^400+1))) ∧
    endpoint + (propagation + shift) ≤ 3 / (2 : ℝ)^(U^400+U+2) := by
  intro stationError endpoint propagation shift hend hprop hshift
  refine ⟨?_, recovery104QuarterCost U endpoint propagation shift hend hprop hshift⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  unfold endpoint propagation shift stationError
  positivity

end Q484.Compression
