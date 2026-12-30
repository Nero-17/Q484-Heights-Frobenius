import Q484.HeightFull.MarkedCurvePoints
import Mathlib.Tactic.LinearCombination

theorem Q484.HeightFull.n12ShortCoefficientTransfer :
  ∀ {K F L : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F] [Field L] [CharZero L]
    (g₂ g₃ : K) (M₀ : WeierstrassCurve F) (σ : F →+* L),
    ((Q484.HeightFull.markedShort g₂ g₃).baseChange F).a₄ = -M₀.c₄ / 48 →
    ((Q484.HeightFull.markedShort g₂ g₃).baseChange F).a₆ = -M₀.c₆ / 864 →
    σ ((Q484.HeightFull.markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄ / 48 ∧
    σ ((Q484.HeightFull.markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆ / 864 ∧
    σ (algebraMap K F g₂) = (M₀.map σ).c₄ / 12 ∧
    σ (algebraMap K F g₃) = (M₀.map σ).c₆ / 216 := by
  intro K F L _ _ _ _ _ _ _ g₂ g₃ M₀ σ r4 r6
  have s4 : σ ((Q484.HeightFull.markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄ / 48 := by
    rw [r4, map_div₀, map_neg, map_ofNat, WeierstrassCurve.map_c₄]
  have s6 : σ ((Q484.HeightFull.markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆ / 864 := by
    rw [r6, map_div₀, map_neg, map_ofNat, WeierstrassCurve.map_c₆]
  refine ⟨s4, s6, ?_, ?_⟩
  · change σ (algebraMap K F (-g₂ / 4)) = -(M₀.map σ).c₄ / 48 at s4
    simp only [map_div₀, map_neg, map_ofNat] at s4
    linear_combination (-4) * s4
  · change σ (algebraMap K F (-g₃ / 4)) = -(M₀.map σ).c₆ / 864 at s6
    simp only [map_div₀, map_neg, map_ofNat] at s6
    linear_combination (-4) * s6
