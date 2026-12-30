import JMapN22GlobalLongIntegralChange
import JMapN22ChangedPointTorsion
import JMapN22ChangedPivotDenominator
import Q484.HeightFull.ChosenSignedPointFinite

open Q484.Crystal
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem Q484.Crystal.n22GlobalLongPivotIntegral :
∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
  ∃ D : ℕ, 0 < D ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      [(W.baseChange F).IsElliptic] (N : ℕ) (_ : 0 < N)
      (P : (W.baseChange F).toAffine.Point), P ≠ 0 → N • P = 0 →
      IsIntegral ℤ (((D * N : ℕ) : F)^2 *
        Q484.Crystal.affineCoords (W.baseChange F).toAffine P false) := by
  intro K _ _ W
  obtain ⟨_, _, a, _, hmodel⟩ := n22GlobalLongIntegralChange K W
  obtain ⟨D, hD, hden⟩ := n22ChangedPivotDenominator K a
  refine ⟨D, hD, ?_⟩
  intro F _ _ _ _ _ N hN P hnz ht
  obtain ⟨h1, h2, h3, h4, h6⟩ := hmodel F
  apply hden F N (affineCoords (W.baseChange F).toAffine P false)
  have ht' := n22ChangedPointTorsion F (W.baseChange F) (a.map (algebraMap K F)) N P ht
  cases P with
  | zero => exact (hnz rfl).elim
  | some x y h =>
    exact Q484.Signed.Direct.signed_torsion_x_integral
      (a.map (algebraMap K F) • W.baseChange F) h1 h2 h3 h4 h6 N hN
      (traceChangePoint (W.baseChange F) (a.map (algebraMap K F)) (.some x y h)) ht'
      (WeierstrassCurve.Affine.Point.some_ne_zero
        ((trace_change_iff (W.baseChange F) (a.map (algebraMap K F)) x y).mpr h))
