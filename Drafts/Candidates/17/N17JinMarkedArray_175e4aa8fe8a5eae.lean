import Q484.HeightGrid.JetSeries
import Q484.JointCrystal.Entry75JinMarkedCut

namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Tensor Q484.Crystal MvPolynomial
variable {I J K : Type} [NormedField K] [CharZero K]

noncomputable def jinMarkedArray (p : ℕ) (x y b g₂ s : K) (i : MarkIndex I J) :
    MarkSeries I J K Unit where
  terms _ := {()}
  jet j _ := C ((p:K)^3 * (initialX x y b g₂ j / (j.factorial:K))) * (C s)^j
  index _ _ _ := .inl i

theorem jinMarkedArray_layer (p : ℕ) (x y b g₂ s : K) (i : MarkIndex I J) (c : I → K) :
    (jinMarkedArray p x y b g₂ s i).layer c =
      jinMarkedLayer p x y b g₂ s (Sum.inl i : MarkParam I J) := by
  funext j
  simp [MarkSeries.layer, markedLayer, jinMarkedArray, smallCoordinate, jinMarkedLayer,
    mul_pow, mul_assoc]

theorem jinMarkedArray_shift {L : Type} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (x y b g₂ s : K) (i : MarkIndex I J) (c : I → K)
    (pt : MarkParam I J → L) (cut : ℕ)
    (hx : ‖g x‖ ≤ (p:ℝ)^3) (hy : ‖g y‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^3) (hg : ‖g g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hq : ‖g s * pt (.inl i)‖ ≤ ((p:ℝ)^6)⁻¹) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      ((p:L)^3 * jetShift (initialX (g x) (g y) (g b) (g g₂)) (g s * pt (.inl i)) 0)
      (eval pt (MvPolynomial.map g (jetCut ((jinMarkedArray p x y b g₂ s i).layer c) cut))) := by
  rw [jinMarkedArray_layer]
  exact entry75JinMarkedCut p g x y b g₂ s (.inl i) pt cut hx hy hb hg hq

end Q484.HeightGrid
