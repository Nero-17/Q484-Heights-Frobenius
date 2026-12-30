import GeoN28PowerScale
import Q484.Katz.Entry77CurveFamily26
import Q484.CrystalFull.JetModelFive

namespace Q484.Height.GeoN28

theorem affineScale {K : Type*} [NormedField K] [CharZero K]
    (p : ℕ) (prime : p.Prime) (hp : ‖(p : K)‖ < 1)
    (e : WeierstrassCurve.VariableChange K) (a : K) (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, (p : K) ^ n ≠ 0 ∧ ‖(p : K) ^ n‖ < r ∧
      (∀ i, ‖(p : K) ^ n * Q484.CrystalFull.jetModelCoeffs (Q484.Katz.entry77CurveSlope26 e) i‖ ≤ 1) ∧
      ∀ t : K, ‖t - a‖ < ‖(p : K) ^ n‖ →
        ∃ u : K, ‖u‖ < 1 ∧ t = a + (p : K) ^ n * u ∧ ‖t - a‖ < r ∧
          ∀ i, Q484.CrystalFull.jetModelCoeffs (Q484.Katz.entry77CurveFamily26 e t) i =
            Q484.CrystalFull.jetModelCoeffs (Q484.Katz.entry77CurveFamily26 e a) i +
              u * ((p : K) ^ n * Q484.CrystalFull.jetModelCoeffs (Q484.Katz.entry77CurveSlope26 e) i) := by
  obtain ⟨n, hn, hs, hv, step⟩ := powerScale p prime hp a
    (Q484.CrystalFull.jetModelCoeffs (Q484.Katz.entry77CurveSlope26 e)) r hr
  refine ⟨n, hn, hs, hv, ?_⟩
  intro t ht
  obtain ⟨u, hu, he, htr, hcoord⟩ := step t ht
  refine ⟨u, hu, he, htr, ?_⟩
  intro i
  rw [← hcoord i, Q484.Katz.entry77CurveFamily26_affine e a t,
    mul_comm (t - a)]
  fin_cases i <;> rfl

end Q484.Height.GeoN28
