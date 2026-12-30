import JMapN22QActual
import JMapN22FrobActual

open Q484.Crystal Q484.CrystalFull IsLocalRing Filter

theorem Q484.Crystal.n22QFrobJoin {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [CompleteSpace K] (k : Type) [Field k] [Finite k]
    (p : ℕ) (hp : Nat.Prime p) (a : ℕ)
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (d : Fin 5 → traceTransportBall K) (u : traceTransportBall K)
    (hu : ‖(u : K)‖ < 1)
    (hd : ∀ j, jetModelCoeffs H' j - jetModelCoeffs H j = u * d j) :
    let q := Nat.card k
    let i := (traceTransportBall K).subtype
    let t := fun j : Fin 5 => i (jetModelCoeffs H' j - jetModelCoeffs H j)
    ∀ᶠ m : ℕ in Filter.atTop,
      let J := jetModelFive (i ∘ jetModelCoeffs H) (i ∘ (fun j => d j ^ (q ^ m)))
      ‖J.Δ.eval ((u : K) ^ (q ^ m))‖ = 1 ∧
      J.Δ.eval ((u : K) ^ (q ^ m)) ≠ 0 ∧
      ∀ j : Fin 5, i (u ^ (q ^ m)) * i (d j ^ (q ^ m)) = t j ^ (q ^ m) ∧
        ‖t j ^ (q ^ m)‖ ≤ ‖(p : K)‖ ^ a ∧
        ‖t j ^ (q ^ m) / (p : K) ^ a‖ ≤ 1 := by
  have red (j : Fin 5) : residue (traceTransportBall K) (jetModelCoeffs H' j) =
      residue (traceTransportBall K) (jetModelCoeffs H j) := by
    rw [← sub_eq_zero, ← map_sub, hd j, map_mul, (jetModelBall_residue_zero_iff u).mpr hu, zero_mul]
  have same : H'.map (residue (traceTransportBall K)) = H.map (residue (traceTransportBall K)) := by
    ext1
    · exact red 0
    · exact red 1
    · exact red 2
    · exact red 3
    · exact red 4
  have base := n22FrobActual k p hp H d u hu 0
  intro q i t
  filter_upwards [Q484.n22QActual H H' same (p : K) q a base.2.1 base.1] with m hm
  have step := n22FrobActual k p hp H d u hu m
  intro J
  refine ⟨step.2.2.1, step.2.2.2.1, fun j => ⟨?_, hm j⟩⟩
  dsimp only [t]
  rw [hd j, map_mul]
  exact step.2.2.2.2 j
