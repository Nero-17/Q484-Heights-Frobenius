import Q484.Readout.CorrectedCharacterJet
import Q484.Readout.ShiftBasis
import Q484.Readout.ShiftResidue
import Q484.Readout.ShiftStandard
namespace Q484.Readout
open Q484.PositiveSection Q484.Smooth Matrix MvPolynomial
open scoped Classical
set_option maxHeartbeats 2200000 in
theorem n7ShiftNeighborhoodPhase : (open Q484.Readout Q484.PositiveSection Q484.Smooth Matrix MvPolynomial in
open scoped Classical in
∀ {n N d : ℕ} [NeZero N] {V G σ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ y : Fin n → ℂ, exp (period y) = 0 ↔ ∀ i, ∃ a : ℤ, y i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (u : Fin d → ℤ) (x : FullGrid (Fin n) N) (r : ℝ) (v : Fin d → ℂ)
    (z : Unit ⊕ σ → ℂ)
    (hz : z (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * v (h.symm (.inl ()))),
    let b := fun j => -u j
    let m := shiftFreq (shiftBaseFreq h) b
    let δ := shiftDelta (shiftBasisDelta h period t mark) b
    (∏ j, character period exp (m j) (exp (t.symm (gridLog period t mark x j)) +
      exp (t.symm (fun l => (r : ℂ) * v (shiftBlock h j l))))) *
      Complex.exp (eval z (additiveCorrection δ) -
        ∑ j, (shiftBasisMatrix h period t mark *ᵥ (fun l => -(u l : ℂ))) j * ((r : ℂ) * v j)) =
      ZMod.stdAddChar (dotProduct (fun j => -(u j : ZMod N)) (shiftRow h x))) := by
  intro n N d _ V G σ _ _ _ h period exp ker t mark u x r v z hz b m δ
  let H := shiftForms (shiftBasisForm h period t) b
  let a := shiftMark (shiftBaseMark h) b
  let ψ := fun y : FullGrid (Fin n) N =>
    Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m y).val / N)
  let w := fun _ : FullGrid (Fin n) N => fun j =>
    characterDirection H δ (h.symm (.inl ())) (fun i => shiftBlock h i) (Pi.single j 1)
  have hs := (correctedCharacterJet period exp ker t mark H m a δ
    (shiftBasis_per h period t b) (shiftBasis_mark h period t mark b)
    (h.symm (.inl ())) (fun i => shiftBlock h i) x r v z hz).unique
      (stationSeries ψ w x r v)
  have hw : shiftBasisMatrix h period t mark *ᵥ (fun l => -(u l : ℂ)) = w x := by
    simpa only [shiftBasisMatrix, w, H, δ, b, Int.cast_neg] using
      shiftDirection_mulVec (shiftBasisForm h period t) (shiftBasisDelta h period t mark)
        (h.symm (.inl ())) (shiftBlock h) b
  have hres : gridCharacterResidue a m x =
      dotProduct (fun j => -(u j : ZMod N)) (shiftRow h x) := by
    exact gridCharacterResidue_sum h (fun j => -(u j : ZMod N)) a m
      (by simp only [a, shiftMark_base, b, Int.cast_neg])
      (by intro j i; simp only [m, shiftFreq_base, b, Int.cast_neg]) x
  rw [hw, Complex.exp_sub, ← mul_div_assoc, hs, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  unfold ψ
  rw [hres, ← shiftStandard, ← Complex.exp_nat_mul]
  congr 1
  ring

end Q484.Readout
