import Q484.CrystalFull.JetModelInterpolate
import Q484.CrystalFull.TransportLineFive

open Q484.Crystal Q484.CrystalFull

theorem Q484.Crystal.n22RationalLineEndpoint :
open Q484.Crystal Q484.CrystalFull in
∀ (F K : Type) [Field F] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
  (ψ : F →+* K) (E₀ E : WeierstrassCurve F)
  (H H' : WeierstrassCurve (traceTransportBall K))
  (u : F) (uBall : ↥(traceTransportBall K)) (d : Fin 5 → ↥(traceTransportBall K)),
  u ≠ 0 →
  H.map (traceTransportBall K).subtype = E₀.map ψ →
  H'.map (traceTransportBall K).subtype = E.map ψ →
  (uBall : K) = ψ u →
  ψ ∘ jetModelSlope E₀ E u = (traceTransportBall K).subtype ∘ d →
  let i := (traceTransportBall K).subtype
  let J := (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)).map (Polynomial.mapRingHom ψ)
  (∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + uBall * d j) ∧
  J = jetModelFive (i ∘ jetModelCoeffs H) (i ∘ d) ∧
  ∀ T : Matrix (Fin 2) (Fin 2) K, TransportLineFive H d (uBall : K) T ↔
    TransportLineEndpoint (J.c₄ * Polynomial.C (12 : K)⁻¹)
      (J.c₆ * Polynomial.C (216 : K)⁻¹) (ψ u) T := by
  intro F K _ _ _ _ _ ψ E₀ E H H' u uBall d hu hH hH' hz hd
  intro i J
  have coeffs (V : WeierstrassCurve (traceTransportBall K)) (W : WeierstrassCurve F)
      (h : V.map i = W.map ψ) :
      i ∘ jetModelCoeffs V = ψ ∘ jetModelCoeffs W := by
    funext j
    fin_cases j
    · exact congrArg WeierstrassCurve.a₁ h
    · exact congrArg WeierstrassCurve.a₂ h
    · exact congrArg WeierstrassCurve.a₃ h
    · exact congrArg WeierstrassCurve.a₄ h
    · exact congrArg WeierstrassCurve.a₆ h
  have hc := coeffs H E₀ hH
  have he := coeffs H' E hH'
  have line : J = jetModelFive (i ∘ jetModelCoeffs H) (i ∘ d) := by
    unfold J
    rw [jetModelFive_map, hc, hd]
  refine ⟨?_, line, ?_⟩
  · intro j
    apply Subtype.ext
    change i (jetModelCoeffs H' j) = i (jetModelCoeffs H j + uBall * d j)
    have h₀ : i (jetModelCoeffs H j) = ψ (jetModelCoeffs E₀ j) := congrFun hc j
    have h₁ : i (jetModelCoeffs H' j) = ψ (jetModelCoeffs E j) := congrFun he j
    have h₂ : i (d j) = ψ (jetModelSlope E₀ E u j) := (congrFun hd j).symm
    have h₃ : i uBall = ψ u := hz
    rw [map_add, map_mul, h₀, h₁, h₂, h₃, ← map_mul, ← map_add, jetModelSlope,
      mul_div_cancel₀ _ hu, add_comm (jetModelCoeffs E₀ j), sub_add_cancel]
  · intro T
    rw [line, hz]
    exact Iff.rfl
