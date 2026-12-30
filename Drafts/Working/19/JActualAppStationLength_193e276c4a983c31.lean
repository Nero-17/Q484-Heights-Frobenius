import JActualAppUniform
import JActualAppStationIndex
import Q484.Spectral.StepLength
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

theorem actualStationLength29 (p : ℕ → ℝ × ℝ) (x : ℕ → ℝ) (s : ℕ) (η : ℝ)
    (start : x 0 = 0) (apex : x s = 1/2)
    (ordered : ∀ i < s, x i ≤ x (i+1))
    (line : ∀ i ≤ s, p i = (x i, 2*η*x i)) (finish : p (s+1) = (1,0)) :
    ∑ i ∈ Finset.range (s+1), cartesianLength (p i) (p (i+1)) =
      1 + 2*((sqrt (1+4*η^2)-1)/2) := by
  have segment (i : ℕ) (hi : i ∈ Finset.range s) :
      cartesianLength (p i) (p (i+1)) =
        (x (i+1)-x i)*sqrt (1+4*η^2) := by
    have h := Finset.mem_range.mp hi
    rw [line i h.le, line (i+1) h]
    change sqrt ((x i - x (i+1))^2 + (2*η*x i - 2*η*x (i+1))^2) = _
    rw [show (x i - x (i+1))^2 + (2*η*x i - 2*η*x (i+1))^2 =
      (x (i+1)-x i)^2 * (1+4*η^2) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sub_nonneg.mpr (ordered i h))]
  have last : cartesianLength (p s) (p (s+1)) = (1/2)*sqrt (1+4*η^2) := by
    rw [line s le_rfl, apex, finish]
    change sqrt (((1:ℝ)/2-1)^2 + (2*η*(1/2)-0)^2) = _
    rw [show ((1:ℝ)/2-1)^2 + (2*η*(1/2)-0)^2 = (1/2:ℝ)^2*(1+4*η^2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [Finset.sum_range_succ, last, Finset.sum_congr rfl segment, ← Finset.sum_mul,
    Finset.sum_range_sub x, apex, start]
  ring

noncomputable def stationAbscissa29 (s : ℕ) (U : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else 1/2 - ((s : ℝ)-i) * (U^3)⁻¹ / s
end Q484.Spectral
