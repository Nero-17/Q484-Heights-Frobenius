import N28ScaledJetOperatorCompat
import Q484.Katz.Entry77LongSolution

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull MvPolynomial

set_option maxHeartbeats 1600000 in
theorem geoN28FlexLong {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
    [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
    [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (B : Matrix (Fin 2) (Fin 2) K)
    (frame : Entry77Pure L p B) (t₀ t e : L) (v : WeierstrassCurve.VariableChange L)
    (H H' : WeierstrassCurve (traceTransportBall K)) (u : traceTransportBall K)
    (eq : algebraMap L K t₀ + (p : K)^n * (u : K) = algebraMap L K t)
    (d : Fin 5 → traceTransportBall K) (hu : ‖(u : K)‖ < 1)
    (hd : ∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u * d j)
    (he : (jetModelFive (jetModelCoeffs H) d).map (Polynomial.mapRingHom (traceTransportBall K).subtype) =
      (v.map (algebraMap L K)).map Polynomial.C • legendreShiftModel
        (Polynomial.C (algebraMap L K t₀) + Polynomial.C ((p : K)^n) * Polynomial.X))
    (line : TransportLineIntrinsic H H' B⁻¹) :
    let D := fun y => algebraMap K (entry77Ring (u : K)) (((p : K)^n)⁻¹) *
      flexJetD (u : K) (algebraMap L K t₀) ((p : K)^n) y
    let x := flexX (u : K) (algebraMap L K t₀) ((p : K)^n)
    ∀ f g : entry77Ring (u : K), D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
      entry77Center (u : K) f = 1 → entry77Center (u : K) g = 0 →
      entry77Center (u : K) (D f) = algebraMap L K e → entry77Center (u : K) (D g) = 1 →
      entry77Endpoint (u : K) f * entry77Endpoint (u : K) (D g) -
        entry77Endpoint (u : K) g * entry77Endpoint (u : K) (D f) = 1 ∧
      ∀ P : MvPolynomial (Fin 2 × Fin 2) L,
        aeval (fun ij => (!![entry77Endpoint (u : K) f,entry77Endpoint (u : K) g;
          entry77Endpoint (u : K) (D f),entry77Endpoint (u : K) (D g)] :
          Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) P = 0 ↔
          X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ P := by
  intro D x
  have hD : D = ⇑(entry77ScaledD (u : K) (algebraMap L K t₀) ((p : K)^n)) :=
    funext (n28_flexD_scaled _ _ _)
  have hx : x = entry77ScaledX (u : K) (algebraMap L K t₀) ((p : K)^n) :=
    n28_flexX_scaled _ _ _
  rw [hD, hx]
  exact frame.longSolution t₀ t e v.u⁻¹ (v.map (algebraMap L K))
    (by rw [Units.val_inv_eq_inv_val, map_inv₀]; rfl) u ((p : K)^n)
    (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) eq d hu hd he line

end Q484.Katz
