import Q484.Scales.PaperDefs
import Q484.MovingCompare.Spaces
import Q484.SignedFull.RetainedSplitParameters

theorem Q484.Mixed.u10NodePriceTransfer :
  ∀ (m D l k d₀ b : ℕ) (E₀ accuracy C₀ : ℝ) (target : Option ℝ),
    1 ≤ m → 1 ≤ D → 8 ≤ Q484.Scales.smoothR m →
    let R := Q484.Scales.smoothR m
    let prec₀ := Q484.Scales.precision (Q484.MovingCompare.exponent l k) m D
    let P := (m:ℝ) * (D:ℝ) ^ (2 * Q484.MovingCompare.exponent l k)
    let T₀ := max (E₀+3) accuracy + 4
    let s₀ := ((d₀+6:ℕ):ℝ) + 1
    let a := s₀ + T₀ + (k:ℝ) + 70 + ((b:ℝ)+1) + 1
    let width := ⌈prec₀ * R ^ a⌉₊
    let C := max C₀ (a+41)
    0 ≤ T₀ → target.elim 2 (fun t => max (E₀+3) t + 4) ≤ T₀ →
    prec₀ = P ∧ 0 < width ∧
    ((3 * (width * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P * R ^ C ∧
    (2:ℝ)^(-(prec₀ * R ^ T₀)) ≤ (2:ℝ)^(-(P * R ^ (target.elim 2 (fun t => max (E₀+3) t + 4)))) ∧
    (2:ℝ)^(prec₀ * R ^ C₀) ≤ (2:ℝ)^(P * R ^ C) := by
  intro m D l k d₀ b E₀ accuracy C₀ target hm hD hR R prec₀ P T₀ s₀ a width C hT htarget
  have hr : 8 ≤ R := hR
  have hr1 : 1 ≤ R := by linarith
  have hexp : 0 ≤ Q484.MovingCompare.exponent l k := by
    unfold Q484.MovingCompare.exponent
    positivity
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hp0 : 0 ≤ P := zero_le_one.trans hp
  have ha : 0 ≤ a := by unfold a s₀; positivity
  have hside := Q484.HeightGrid.retainedSideCost hp hr ha
  have hC : a + 41 ≤ C := le_max_right _ _
  have hC₀ : C₀ ≤ C := le_max_left _ _
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change 0 < ⌈P * R ^ a⌉₊
    exact Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one
      (one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr1 ha)))
  · exact hside.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hC) hp0)
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr1 htarget) hp0))
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hC₀) hp0)
