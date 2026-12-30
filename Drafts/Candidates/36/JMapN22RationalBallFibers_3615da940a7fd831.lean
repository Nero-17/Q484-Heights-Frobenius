import Q484.CrystalFull.JetModelInterpolateBall

open Q484.Crystal Q484.CrystalFull

theorem Q484.Crystal.n22RationalBallFibers :
open Q484.Crystal Q484.CrystalFull in
∀ (F L R : Type) [Field F] [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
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
    ∃ z : traceTransportBall L, (z : L) = ψ u ∧ 0 < ‖(z : L)‖ ∧ ‖(z : L)‖ < 1 ∧
      let a := fun j => (c j : L) - f (jetModelCoeffs J₀ j)
      let v := fun j => (d j : L)
      ∃ (close : ∀ j, ‖a j‖ < 1) (last : ∀ j, ‖(a + (z : L) • v) j‖ < 1),
        (jetModelUniversal J₀).map (traceIntegralEval f hf a close) = H ∧
        (jetModelUniversal J₀).map (traceIntegralEval f hf (a + (z : L) • v) last) = H' := by
  intro F L R _ _ _ _ _ ψ β J₀ E₀ E H H' i f hf u hu hsmall c d eqC eqD refClose hH hH'
  have pos : 0 < ‖ψ u‖ := norm_pos_iff.mpr (fun h => hu (ψ.injective (h.trans (map_zero ψ).symm)))
  refine ⟨⟨ψ u, hsmall.le⟩, rfl, pos, hsmall, ?_⟩
  intro a v
  have close : ∀ j, ‖a j‖ < 1 := by
    intro j
    change ‖i (c j) - f (jetModelCoeffs J₀ j)‖ < 1
    rw [← show ψ (jetModelCoeffs E₀ j) = i (c j) from congrFun eqC j]
    exact refClose j
  have last := jetModelInterpolate_last f J₀ c d close (ψ u) hsmall
  exact ⟨close, last, jetModelInterpolate_fibers ψ f hf J₀ E₀ E u hu c d eqC eqD close last H H' hH hH'⟩
