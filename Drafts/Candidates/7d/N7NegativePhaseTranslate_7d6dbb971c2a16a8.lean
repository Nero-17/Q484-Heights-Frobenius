import Q484.JointCrystal.CurveBoxPhase
import Q484.QuantFull.SourceApproxJet
namespace Q484.MovingCompare
open Q484.CompareFull Q484.QuantTheta Q484.FourierCut Matrix
open scoped Classical Matrix
set_option maxHeartbeats 2200000
theorem n7NegativePhaseTranslate : open Q484.CompareFull Q484.QuantTheta Q484.FourierCut Matrix in
open scoped Classical Matrix in
∀ {d m N : ℕ} [NeZero N] (u : BoundedFrequency d m)
    (x : Fin d → ZMod N) (V : Matrix (Fin d) (Fin d) ℂ)
    (ξ : Fin d → ℂ) (period : Fin d → ℤ),
    let center := fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)
    let y := center + (fun j => (period j : ℂ)) + ∑ i, ξ i • symbolDirections V i
    Complex.exp (sourceModeLinear u y -
      ∑ j, (V *ᵥ (fun l => -(u.val l : ℂ))) j * ξ j) =
      ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) x) := by
  classical
  intro d m N _ u x V ξ period center y
  have hd (i : Fin d) : sourceModeLinear u (symbolDirections V i) =
      (V *ᵥ (fun j => -(u.val j : ℂ))) i := by
    have h := congrFun (symbolDirections_mulVec V (-u.val)) i
    rw [complexSymbol_axisFrequency, Finset.mul_sum] at h
    simp only [Pi.neg_apply, Int.cast_neg] at h
    rw [← h, sourceModeLinear_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hp : Complex.exp (sourceModeLinear u (fun j => (period j : ℂ))) = 1 := by
    rw [sourceModeLinear_apply, ← Complex.exp_int_mul_two_pi_mul_I (∑ j, -u.val j * period j)]
    congr 1
    push_cast
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc : Complex.exp (sourceModeLinear u center) =
      realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N x)) (-u.val) := by
    rw [realPhase_eq_exp, phaseZ, sourceModeLinear_apply]
    congr 1
    simp only [Pi.neg_apply, center]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs : sourceModeLinear u (∑ i, ξ i • symbolDirections V i) =
      ∑ j, (V *ᵥ (fun l => -(u.val l : ℂ))) j * ξ j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hd, smul_eq_mul, mul_comm]
  rw [show y = center + (fun j => (period j : ℂ)) + ∑ i, ξ i • symbolDirections V i from rfl,
    map_add, hs, add_sub_cancel_right, map_add, Complex.exp_add, hp, mul_one, hc,
    Q484.JointCrystal.curvePhaseGrid]
  simp only [Pi.neg_apply, Int.cast_neg, dotProduct]
end Q484.MovingCompare
