import N7ShiftNeighborhoodPhase
import N7NegativePhaseTranslate
namespace Q484.Readout
open Q484.PositiveSection Q484.Smooth Q484.CompareFull Q484.QuantTheta Q484.FourierCut Matrix MvPolynomial
open scoped Classical Matrix
set_option maxHeartbeats 2200000 in
theorem n7MarkedProductSourceMode : (open Q484.Readout Q484.PositiveSection Q484.Smooth Q484.CompareFull Q484.QuantTheta Q484.FourierCut Matrix MvPolynomial in
open scoped Classical Matrix in
∀ {n N d M : ℕ} [NeZero N] {V G σ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ y : Fin n → ℂ, exp (period y) = 0 ↔ ∀ i, ∃ a : ℤ, y i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (u : BoundedFrequency d M) (x : FullGrid (Fin n) N) (r : ℝ) (v : Fin d → ℂ)
    (z : Unit ⊕ σ → ℂ) (branch : Fin d → ℤ)
    (hz : z (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * v (h.symm (.inl ()))),
    let b := fun j => -u.val j
    let m := shiftFreq (shiftBaseFreq h) b
    let δ := shiftDelta (shiftBasisDelta h period t mark) b
    let center := fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (shiftRow h x)) j : ℂ)
    let y := center + (fun j => (branch j : ℂ)) +
      ∑ i, ((r : ℂ) * v i) • symbolDirections (shiftBasisMatrix h period t mark) i
    (∏ j, character period exp (m j) (exp (t.symm (gridLog period t mark x j)) +
      exp (t.symm (fun l => (r : ℂ) * v (shiftBlock h j l))))) *
      Complex.exp (eval z (additiveCorrection δ)) = Complex.exp (sourceModeLinear u y)) := by
  intro n N d M _ V G σ _ _ _ h period exp ker t mark u x r v z branch hz b m δ center y
  let slope := ∑ j, (shiftBasisMatrix h period t mark *ᵥ (fun l => -(u.val l : ℂ))) j * ((r : ℂ) * v j)
  have hp := n7ShiftNeighborhoodPhase h period exp ker t mark u.val x r v z hz
  have hs := Q484.MovingCompare.n7NegativePhaseTranslate u (shiftRow h x)
    (shiftBasisMatrix h period t mark) (fun j => (r : ℂ) * v j) branch
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-slope))
  simpa only [sub_eq_add_neg, Complex.exp_add, mul_assoc] using hp.trans hs.symm

end Q484.Readout
