import JMapN22FiveUnit

namespace Q484.Crystal

theorem n22FrobLineUnit {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (d : Fin 5 → traceTransportBall K) (u : traceTransportBall K)
    (hu : ‖(u : K)‖ < 1) (q : ℕ) (hq : 1 ≤ q) (m : ℕ) :
    let i := (traceTransportBall K).subtype
    let J := Q484.CrystalFull.jetModelFive (i ∘ Q484.CrystalFull.jetModelCoeffs H)
      (i ∘ (fun j => d j ^ (q ^ m)))
    ‖J.Δ.eval ((u : K) ^ (q ^ m))‖ = 1 ∧
    J.Δ.eval ((u : K) ^ (q ^ m)) ≠ 0 ∧
    ∀ j : Fin 5, i (u ^ (q ^ m)) * i (d j ^ (q ^ m)) =
      (i u * i (d j)) ^ (q ^ m) := by
  intro i J
  have hp : 0 < q ^ m := pow_pos (Nat.lt_of_succ_le hq) m
  have hv : ‖i (u ^ (q ^ m))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hu (Nat.ne_of_gt hp)
  have h := n22FiveUnit H (fun j => d j ^ (q ^ m)) (u ^ (q ^ m)) hv
  change ‖J.Δ.eval (i (u ^ (q ^ m)))‖ = 1 ∧
    J.Δ.eval (i (u ^ (q ^ m))) ≠ 0 at h
  rw [map_pow] at h
  refine ⟨h.1, h.2, ?_⟩
  intro j
  rw [map_pow, map_pow, mul_pow]

end Q484.Crystal
