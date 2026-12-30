import Q484.Crystal.AffineChart
import Q484.HeightFull.MarkedUnitNormalize
import JMapN22LongDisk
import JMapN22LocalBound

namespace Q484.Crystal

theorem n22PointChart {K I : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] [Finite I]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)
    (v : W.Point → I → K) (hv : ∀ Q, ∃ i, v Q i ≠ 0)
    (P : W.Point) (hp : P ≠ 0) (N : ℕ) (hn : 0 < N) (tors : N • P = 0)
    (z : W.Point → K)
    (parameter : ∀ Q, z Q = -(Q484.Crystal.affineCoords W Q false / Q484.Crystal.affineCoords W Q true))
    (step : 1 < ‖Q484.Crystal.affineCoords W P false‖ → ‖z P‖ < 1 →
      ∀ Q : W.Point, (Q = 0 ∨ 1 < ‖Q484.Crystal.affineCoords W Q false‖) → ‖z Q‖ ≤ ‖z P‖ →
        ((P+Q) = 0 ∨ 1 < ‖Q484.Crystal.affineCoords W (P+Q) false‖) ∧
          ‖z (P+Q) - z P - z Q‖ ≤ ‖z P‖^2)
    (c : K) (C err : ℝ) (hc : 0 ≤ C) (coord : W.Point → Fin 3 → K)
    (row : ∀ chart : W.Point → I, (∀ Q, v Q (chart Q) ≠ 0) →
      (∀ Q i, ‖v Q i / v Q (chart Q)‖ ≤ 1) →
      ∀ j, Real.log (max 1 ‖coord P j‖) ≤ err + C * (Real.log (‖(N : K)‖⁻¹) +
        Real.log (max 1 ‖Q484.Crystal.affineCoords W P false + c‖) / 2)) :
    ∀ j, Real.log (max 1 ‖coord P j‖) ≤ err + (C / 2) * Real.log (max 1 ‖c‖) +
      (2 * C) * Real.log (‖(N : K)‖⁻¹) := by
  obtain ⟨chart, nonzero, normalized⟩ :=
    Q484.Height.MarkedUnit.exists_normalized_chart v hv (RingHom.id K)
  have he : (affineCoords W P true)^2 + (W.a₁ * affineCoords W P false + W.a₃) *
      affineCoords W P true = (affineCoords W P false)^3 +
        (W.a₂ * (affineCoords W P false)^2 + W.a₄ * affineCoords W P false + W.a₆) := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y h =>
      have eqn := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at eqn
      change y^2 + (W.a₁*x + W.a₃)*y = x^3 + (W.a₂*x^2 + W.a₄*x + W.a₆)
      simpa only [add_mul,add_assoc] using eqn
  have hz : z 0 = 0 := by
    rw [parameter]
    change -((0 : K) / 0) = 0
    simp
  obtain ⟨disk, translate⟩ := n22LongDisk W.a₁ W.a₂ W.a₃ W.a₄ W.a₆
    (affineCoords W P false) (affineCoords W P true) c P N tors h₁ h₂ h₃ h₄ h₆ he z hz
    (fun _ => parameter P) (fun Q => Q = 0 ∨ 1 < ‖affineCoords W Q false‖) (Or.inl rfl) step
  exact n22LongModelRow ‖(N : K)‖ ‖affineCoords W P false‖ ‖affineCoords W P false + c‖
    ‖c‖ C err (fun j => Real.log (max 1 ‖coord P j‖))
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')) (IsUltrametricDist.norm_natCast_le_one K N)
    hc disk translate (row chart nonzero normalized)

end Q484.Crystal
