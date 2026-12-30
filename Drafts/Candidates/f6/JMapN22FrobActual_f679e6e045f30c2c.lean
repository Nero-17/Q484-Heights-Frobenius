import JMapN22FrobLineUnit

namespace Q484.Crystal

theorem n22FrobActual {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (k : Type) [Field k] [Finite k] (p : ℕ) (hp : Nat.Prime p)
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (d : Fin 5 → traceTransportBall K) (u : traceTransportBall K)
    (hu : ‖(u : K)‖ < 1) (m : ℕ) :
    let q := Nat.card k
    let i := (traceTransportBall K).subtype
    let J := Q484.CrystalFull.jetModelFive (i ∘ Q484.CrystalFull.jetModelCoeffs H)
      (i ∘ (fun j => d j ^ (q ^ m)))
    2 ≤ q ∧ (p : K) ≠ 0 ∧
    ‖J.Δ.eval ((u : K) ^ (q ^ m))‖ = 1 ∧
    J.Δ.eval ((u : K) ^ (q ^ m)) ≠ 0 ∧
    ∀ j : Fin 5, i (u ^ (q ^ m)) * i (d j ^ (q ^ m)) =
      (i u * i (d j)) ^ (q ^ m) := by
  have hq : 1 < Nat.card k := by
    letI := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact ⟨hq, Nat.cast_ne_zero.mpr hp.ne_zero,
    n22FrobLineUnit H d u hu (Nat.card k) hq.le m⟩

end Q484.Crystal
