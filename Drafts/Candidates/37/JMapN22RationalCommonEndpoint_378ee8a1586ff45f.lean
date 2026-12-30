import JMapN22RationalBallFibers
import JMapN22RationalLineEndpoint
import Q484.CrystalFull.TransportLineIntrinsic

open Q484.Crystal Q484.CrystalFull

theorem Q484.Crystal.n22RationalCommonEndpoint :
open Q484.Crystal Q484.CrystalFull in
∀ (F L R : Type) [Field F] [NormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
  [CommRing R] (ψ : F →+* L) (β : R →+* ↥(traceTransportBall L))
  (J₀ : WeierstrassCurve R) (E₀ E : WeierstrassCurve F)
  (H H' : WeierstrassCurve (traceTransportBall L)),
  let i := (traceTransportBall L).subtype
  let f := i.comp β
  ∀ (hf : ∀ x, ‖f x‖ ≤ 1) (u : F), u ≠ 0 → ‖ψ u‖ < 1 →
  ∀ (c d : Fin 5 → traceTransportBall L),
    ψ ∘ jetModelCoeffs E₀ = i ∘ c →
    ψ ∘ jetModelSlope E₀ E u = i ∘ d →
    (∀ j, ‖ψ (jetModelCoeffs E₀ j) - f (jetModelCoeffs J₀ j)‖ < 1) →
    H.map i = E₀.map ψ → H'.map i = E.map ψ →
    ∀ T : Matrix (Fin 2) (Fin 2) L, TransportLineIntrinsic H H' T →
    ∃ z : traceTransportBall L, (z : L) = ψ u ∧ 0 < ‖(z : L)‖ ∧ ‖(z : L)‖ < 1 ∧
      let a := fun j => (c j : L) - f (jetModelCoeffs J₀ j)
      let v := fun j => (d j : L)
      ∃ (close : ∀ j, ‖a j‖ < 1) (last : ∀ j, ‖(a + (z : L) • v) j‖ < 1),
        (jetModelUniversal J₀).map (traceIntegralEval f hf a close) = H ∧
        (jetModelUniversal J₀).map (traceIntegralEval f hf (a + (z : L) • v) last) = H' ∧
        let J := (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)).map (Polynomial.mapRingHom ψ)
        TransportLineEndpoint (J.c₄ * Polynomial.C (12 : L)⁻¹)
          (J.c₆ * Polynomial.C (216 : L)⁻¹) (ψ u) T := by
  intro F L R _ _ _ _ _ _ ψ β J₀ E₀ E H H' i f hf u hu hsmall c d eqC eqD refClose hH hH' T line
  obtain ⟨z, hz, hpos, hlt, close, last, hstart, hend⟩ :=
    Q484.Crystal.n22RationalBallFibers F L R ψ β J₀ E₀ E H H' hf u hu hsmall
      c d eqC eqD refClose hH hH'
  obtain ⟨diff, _, endpoint⟩ :=
    Q484.Crystal.n22RationalLineEndpoint F L ψ E₀ E H H' u z d hu hH hH' hz eqD
  exact ⟨z, hz, hpos, hlt, close, last, hstart, hend, (endpoint T).mp (line z d hlt diff)⟩
