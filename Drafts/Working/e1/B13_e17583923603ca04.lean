import Mathlib
namespace Q484.Height

theorem bench17_B13 {K : Type*} [NormedField K]
    (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (q σ d : K → K) (t : K) (ht : t ≠ 0)
    (hq : ‖q t - t‖ < ‖t‖)
    (hs : ‖σ (q t) - q t‖ < ‖q t‖)
    (hd : ∃ u : K, ‖u‖ = 1 ∧ d t = t * u) :
    ‖d t‖ = ‖t‖ ∧ ‖q t‖ = ‖t‖ ∧ ‖σ (q t)‖ = ‖q t‖ ∧
      d t ≠ 0 ∧ q t ≠ 0 ∧ σ (q t) ≠ 0 ∧ ‖σ (q t) / d t‖ = 1 := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.Height
