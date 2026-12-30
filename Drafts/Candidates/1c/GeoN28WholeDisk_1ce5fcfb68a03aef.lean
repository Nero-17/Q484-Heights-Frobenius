import GeoN28BallScale
import Q484.Katz.Entry77LineScaled
import Q484.CrystalFull.JetModelBall

namespace Q484.Height.GeoN28
open Q484.Crystal Q484.CrystalFull Q484.Katz IsLocalRing

set_option maxHeartbeats 1600000 in
theorem wholeDisk {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) (prime : p.Prime) (hp : ‖(p : K)‖ < 1)
    (e : WeierstrassCurve.VariableChange K) (a : K) (r : ℝ) (hr : 0 < r)
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (h : H.map (traceTransportBall K).subtype = e • legendreShiftModel a) :
    ∃ n : ℕ, (p : K) ^ n ≠ 0 ∧ ‖(p : K) ^ n‖ < r ∧
      ∀ t : K, ‖t - a‖ < ‖(p : K) ^ n‖ →
        ∃ u : traceTransportBall K, ‖(u : K)‖ < 1 ∧ a + (p : K) ^ n * (u : K) = t ∧
          ‖t - a‖ < r ∧ ∃ H' : WeierstrassCurve (traceTransportBall K),
            H'.map (traceTransportBall K).subtype = e • legendreShiftModel t ∧
            H'.map (residue _) = H.map (residue _) ∧ H'.IsElliptic ∧
            ∀ T : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic H H' T →
              TransportLineEndpoint (entry77ScaledA a ((p : K)^n) (e.u.val⁻¹))
                (entry77ScaledB a ((p : K)^n) (e.u.val⁻¹)) (u : K) T := by
  obtain ⟨n, hn, hs, d, he, step⟩ := ballScale p prime hp e a r hr H h
  refine ⟨n, hn, hs, ?_⟩
  intro t ht
  obtain ⟨u, hu, eq, htr, allModels⟩ := step t ht
  let b := fun j => jetModelCoeffs H j + u * d j
  let H' : WeierstrassCurve (traceTransportBall K) := ⟨b 0, b 1, b 2, b 3, b 4⟩
  have ev := congrArg (fun Y : WeierstrassCurve (Polynomial K) =>
    Y.map (Polynomial.evalRingHom (u : K))) he
  have ec : (Polynomial.evalRingHom (u : K)).comp Polynomial.C = RingHom.id K := by
    ext x
    simp
  dsimp only at ev
  rw [← WeierstrassCurve.map_variableChange, WeierstrassCurve.VariableChange.map_map,
    ec, WeierstrassCurve.VariableChange.map_id] at ev
  have left : ((jetModelFive (jetModelCoeffs H) d).map
      (Polynomial.mapRingHom (traceTransportBall K).subtype)).map
        (Polynomial.evalRingHom (u : K)) = H'.map (traceTransportBall K).subtype := by
    rw [jetModelFive_map]
    ext1 <;> simp [jetModelFive, WeierstrassCurve.map, H', b]
  have right : (legendreShiftModel (Polynomial.C a +
      Polynomial.C ((p : K)^n) * Polynomial.X)).map (Polynomial.evalRingHom (u : K)) =
      legendreShiftModel t := by
    ext1 <;> simp [legendreShiftModel, WeierstrassCurve.map, eq]
  rw [left, right] at ev
  have hd := allModels H' ev
  have res : H'.map (residue _) = H.map (residue _) := by
    have same (j : Fin 5) : residue (traceTransportBall K) (jetModelCoeffs H' j) =
        residue (traceTransportBall K) (jetModelCoeffs H j) := by
      rw [hd, map_add, map_mul, (jetModelBall_residue_zero_iff u).mpr hu, zero_mul, add_zero]
    ext1
    · exact same 0
    · exact same 1
    · exact same 2
    · exact same 3
    · exact same 4
  have good : H'.IsElliptic := by
    constructor
    apply isUnit_of_map_unit (residue (traceTransportBall K))
    rw [← WeierstrassCurve.map_Δ, res, WeierstrassCurve.map_Δ]
    exact H.isUnit_Δ.map _
  refine ⟨u, hu, eq, htr, H', ev, res, good, ?_⟩
  intro T line
  exact entry77LineScaled a ((p : K)^n) e u d hu hd he T line

end Q484.Height.GeoN28
