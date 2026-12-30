import Q484.Crystal.ExceptionFiniteFunctor

namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing Filter
set_option maxHeartbeats 8500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

theorem n26EndpointConjugacy {K : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (A B : WeierstrassCurve (Q484.Crystal.traceTransportBall K))
    [A.IsElliptic] [B.IsElliptic]
    (same : A.map (IsLocalRing.residue _) = B.map (IsLocalRing.residue _))
    (U : Matrix (Fin 2) (Fin 2) K)
    (path : Q484.CrystalFull.TransportLineIntrinsic A B U) :
    letI := Q484.Crystal.transport_ball_algebra p K
    letI := Q484.CrystalFull.transportFiniteComplete (K:=K) p
    let emb := (Q484.Crystal.traceTransportBall K).subtype
    ∃ (r : ℕ), Nat.card (IsLocalRing.ResidueField (Q484.Crystal.traceTransportBall K)) = p^r ∧
    ∃ (hball : ¬ IsUnit (p : Q484.Crystal.traceTransportBall K))
      (W Z : WeierstrassCurve (Q484.Crystal.traceTransportBall K))
      (_ : W.IsElliptic) (_ : Z.IsElliptic),
      W.map (IsLocalRing.residue _) = A.map (IsLocalRing.residue _) ∧
      Z.map (IsLocalRing.residue _) = A.map (IsLocalRing.residue _) ∧
      (U⁻¹).det = 1 ∧
      (∀ X, Q484.CrystalFull.CrystalShortCompare p r A B W X ↔ X = U⁻¹) ∧
    ∀ X Y : Matrix (Fin 2) (Fin 2) (Q484.Crystal.traceTransportBall K),
    (Filter.Eventually (fun m : ℕ =>
      ∀ (l : Q484.Crystal.TraceFrobRelated p (r*m) A W)
        (j : Q484.Crystal.TraceFrobRelated p (r*m) B W)
        (k : Q484.Crystal.TraceFrobRelated p (r*m) A Z)
        (t : Q484.Crystal.TraceFrobRelated p (r*m) B Z) (n : ℕ),
      let π := Ideal.Quotient.mk ((Ideal.span {(p : Q484.Crystal.traceTransportBall K)})^(n+1))
      Q484.Crystal.TransportArrowCrys ((l.matrix hball).map π) ((j.matrix hball).map π)
        ((k.matrix hball).map π) ((t.matrix hball).map π) (X.map π) (Y.map π)) Filter.atTop) →
    Q484.Crystal.traceGauge (Q484.Crystal.transportShortEntry B) * Y.map emb *
        Q484.Crystal.traceGauge (-Q484.Crystal.transportShortEntry B) =
      U * (Q484.Crystal.traceGauge (Q484.Crystal.transportShortEntry A) * X.map emb *
        Q484.Crystal.traceGauge (-Q484.Crystal.transportShortEntry A)) * U⁻¹ := by
  letI := transport_ball_algebra p K
  letI := transportFiniteComplete (K:=K) p
  obtain ⟨r,cr,hball,W,Z,gw,gz,hw,hz,S,hs,ds,cs,sq⟩ :=
    exceptionFiniteFunctor p A B same.symm
  have nz : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have sm : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  have e := hs.unique path same p nz sm
  subst S
  refine ⟨r,cr,hball,W,Z,gw,gz,hw,hz,ds,cs,?_⟩
  intro X Y step
  have h := congrArg Matrix.transpose (sq X Y step)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h
  have u : IsUnit U.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_eq_one] at ds
    rw [ds]
    exact isUnit_one
  rw [Matrix.mul_assoc U, h, ← Matrix.mul_assoc U, Matrix.mul_nonsing_inv _ u, one_mul]

end Q484.Crystal
