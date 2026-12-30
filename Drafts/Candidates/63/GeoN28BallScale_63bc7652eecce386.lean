import GeoN28AffineScale
import Q484.Katz.Entry77LongSlope

namespace Q484.Height.GeoN28
open Q484.Crystal Q484.CrystalFull Q484.Katz

theorem ballScale {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (p : ℕ) (prime : p.Prime) (hp : ‖(p : K)‖ < 1)
    (e : WeierstrassCurve.VariableChange K) (a : K) (r : ℝ) (hr : 0 < r)
    (H : WeierstrassCurve (traceTransportBall K))
    (h : H.map (traceTransportBall K).subtype = e • legendreShiftModel a) :
    ∃ n : ℕ, (p : K) ^ n ≠ 0 ∧ ‖(p : K) ^ n‖ < r ∧
      ∃ d : Fin 5 → traceTransportBall K,
        (jetModelFive (jetModelCoeffs H) d).map (Polynomial.mapRingHom (traceTransportBall K).subtype) =
          e.map Polynomial.C • legendreShiftModel (Polynomial.C a + Polynomial.C ((p : K) ^ n) * Polynomial.X) ∧
        ∀ t : K, ‖t - a‖ < ‖(p : K) ^ n‖ →
          ∃ u : traceTransportBall K, ‖(u : K)‖ < 1 ∧ a + (p : K) ^ n * (u : K) = t ∧
            ‖t - a‖ < r ∧ ∀ H' : WeierstrassCurve (traceTransportBall K),
              H'.map (traceTransportBall K).subtype = e • legendreShiftModel t →
              ∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u * d j := by
  have mapped (Y : WeierstrassCurve (traceTransportBall K)) :
      (traceTransportBall K).subtype ∘ jetModelCoeffs Y =
        jetModelCoeffs (Y.map (traceTransportBall K).subtype) := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨n, hn, hs, hv, step⟩ := affineScale p prime hp e a r hr
  let d : Fin 5 → traceTransportBall K :=
    fun j => ⟨(p : K) ^ n * jetModelCoeffs (entry77CurveSlope26 e) j, hv j⟩
  refine ⟨n, hn, hs, d, ?_, ?_⟩
  · have hd : (traceTransportBall K).subtype ∘ d = fun j => (p : K) ^ n * entry77Slope e j := by
      funext j
      fin_cases j <;> rfl
    rw [jetModelFive_map, mapped, h, hd, entry77LongSlope]
  · intro t ht
    obtain ⟨u, hu, he, htr, hc⟩ := step t ht
    refine ⟨⟨u, hu.le⟩, hu, he.symm, htr, ?_⟩
    intro H' h' j
    apply Subtype.ext
    have y := congrFun (mapped H') j
    have x := congrFun (mapped H) j
    rw [Function.comp_apply, h'] at y
    rw [Function.comp_apply, h] at x
    change (traceTransportBall K).subtype (jetModelCoeffs H' j) =
      (traceTransportBall K).subtype (jetModelCoeffs H j) + u * (d j : K)
    rw [y, x]
    exact hc j

end Q484.Height.GeoN28
