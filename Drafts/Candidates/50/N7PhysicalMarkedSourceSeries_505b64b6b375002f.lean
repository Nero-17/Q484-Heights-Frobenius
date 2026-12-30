import N7MarkedProductSourceMode
import Q484.Readout.ShiftPhysical
namespace Q484.Readout
open Q484.PositiveSection Q484.Smooth Q484.CompareFull Q484.QuantTheta Q484.FourierCut Matrix MvPolynomial
open scoped Classical Matrix
set_option maxHeartbeats 2200000 in
theorem n7PhysicalMarkedSourceSeries : (open Q484.Readout Q484.PositiveSection Q484.Smooth Q484.CompareFull Q484.QuantTheta Q484.FourierCut Matrix MvPolynomial in
open scoped Classical Matrix in
∀ {n N d M : ℕ} [NeZero N] {V G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ y : Fin n → ℂ, exp (period y) = 0 ↔ ∀ i, ∃ a : ℤ, y i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (u : BoundedFrequency d M) (x : FullGrid (Fin n) N) (r : ℝ) (v : Fin d → ℂ)
    (branch : Fin d → ℤ),
    let center := fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (shiftRow h x)) j : ℂ)
    let y := center + (fun j => (branch j : ℂ)) +
      ∑ i, ((r : ℂ) * v i) • symbolDirections (shiftBasisMatrix h period t mark) i
    HasSum (fun k => Q484.Readout.physicalJet (N := N) h period t mark
      (fun j => -u.val j) x k * (r : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
      (Complex.exp (sourceModeLinear u y))) := by
  intro n N d M _ V G _ _ _ h period exp ker t mark u x r v branch center y
  let z : Unit ⊕ Unit → ℂ := fun _ =>
    (x.1.val : ℂ) / N + (r : ℂ) * v (h.symm (.inl ()))
  let b := fun j => -u.val j
  have hs := correctedCharacterJet period exp ker t mark
    (shiftForms (shiftBasisForm h period t) b) (shiftFreq (shiftBaseFreq h) b)
    (shiftMark (shiftBaseMark h) b) (shiftDelta (shiftBasisDelta h period t mark) b)
    (shiftBasis_per h period t b) (shiftBasis_mark h period t mark b)
    (h.symm (.inl ())) (shiftBlock h) x r v z rfl
  have he := n7MarkedProductSourceMode h period exp ker t mark u x r v z branch rfl
  exact he ▸ hs

end Q484.Readout
