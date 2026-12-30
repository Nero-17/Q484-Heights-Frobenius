import JMapN22QPowerCongruence
import Q484.CrystalFull.JetModelBall

open Q484.Crystal Q484.CrystalFull IsLocalRing Filter

theorem Q484.n22QActual {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] (H H' : WeierstrassCurve (traceTransportBall K))
    (same : H'.map (residue (traceTransportBall K)) = H.map (residue (traceTransportBall K)))
    (p : K) (q a : ℕ) (hp : p ≠ 0) (hq : 2 ≤ q) :
    let t := fun j : Fin 5 => ((jetModelCoeffs H' j - jetModelCoeffs H j : traceTransportBall K) : K)
    ∀ᶠ m : ℕ in atTop, ∀ j : Fin 5,
      ‖t j ^ (q ^ m)‖ ≤ ‖p‖ ^ a ∧ ‖t j ^ (q ^ m) / p ^ a‖ ≤ 1 := by
  intro t
  have ht (j : Fin 5) : ‖t j‖ < 1 := by
    apply (jetModelBall_residue_zero_iff (jetModelCoeffs H' j - jetModelCoeffs H j)).mp
    rw [map_sub, sub_eq_zero]
    have hj := congrArg (fun Y => jetModelCoeffs Y j) same
    fin_cases j <;> exact hj
  exact Q484.n22QPowerCongruence t p q a ht (norm_pos_iff.mpr hp) hq
