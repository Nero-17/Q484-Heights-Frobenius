import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetModelBall

namespace Q484.Crystal

theorem n22FiveUnit {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (d : Fin 5 → traceTransportBall K) (u : traceTransportBall K)
    (hu : ‖(u : K)‖ < 1) :
    let i := (traceTransportBall K).subtype
    let J := Q484.CrystalFull.jetModelFive (i ∘ Q484.CrystalFull.jetModelCoeffs H) (i ∘ d)
    ‖J.Δ.eval (u : K)‖ = 1 ∧ J.Δ.eval (u : K) ≠ 0 := by
  intro i J
  let E : WeierstrassCurve (traceTransportBall K) :=
    ⟨H.a₁ + u * d 0, H.a₂ + u * d 1, H.a₃ + u * d 2,
      H.a₄ + u * d 3, H.a₆ + u * d 4⟩
  have red : E.map (IsLocalRing.residue (traceTransportBall K)) =
      H.map (IsLocalRing.residue (traceTransportBall K)) := by
    ext1 <;> simp [E, WeierstrassCurve.map,
      (Q484.CrystalFull.jetModelBall_residue_zero_iff u).mpr hu]
  have unit : IsUnit E.Δ := by
    apply Q484.CrystalFull.jetModelBall_localUnit
    rw [← WeierstrassCurve.map_Δ, red, WeierstrassCurve.map_Δ]
    exact (H.isUnit_Δ.map (IsLocalRing.residue (traceTransportBall K))).ne_zero
  have he : J.map (Polynomial.evalRingHom (u : K)) = E.map i := by
    ext1 <;> simp [J, E, WeierstrassCurve.map, Q484.CrystalFull.jetModelFive,
      Q484.CrystalFull.jetModelCoeffs, i]
  have eq := congrArg (fun W : WeierstrassCurve K => W.Δ) he
  change (J.map (Polynomial.evalRingHom (u : K))).Δ = (E.map i).Δ at eq
  rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at eq
  change J.Δ.eval (u : K) = i E.Δ at eq
  rw [eq]
  exact ⟨(Q484.CrystalFull.jetModelBall_isUnit_iff E.Δ).mp unit, (unit.map i).ne_zero⟩

end Q484.Crystal
