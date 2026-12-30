import Q484.Corners.BoxReorder
import Q484.TraceNext.LiftLocal
import Q484.Smooth.BlockFlatten

namespace Q484.Corners
open Q484.TraceNext Q484.Smooth
open scoped Classical

theorem earlyN5BoxJetRegister55 {P W I K A : Type} [Nonempty P] [DecidableEq P] [DecidableEq W]
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype A] [DecidableEq A]
    {N : ℕ} [NeZero N] (e : (W × (I → Fin N)) ≃ (K → A))
    (i : K) (M : Matrix A A ℂ) (f : I → ℤ)
    (passive : ∀ (z : W) (y : I → Fin N) (j : K), j ≠ i →
      e (z,shiftLetters N (-f) y) j = e (z,y) j) :
    boxRegister P (jointShift e i M) = blockShiftLetter N (P × W) f ↔
      ∀ (z : W) (y : I → Fin N) (a : A),
        M a (e (z,y) i) = if a = e (z,shiftLetters N (-f) y) i then 1 else 0 := by
  have hn := blockShiftLetter_neg N (P × W) (-f)
  rw [neg_neg] at hn
  constructor
  · intro h z y a
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨⟨w,x⟩,hx⟩ := e.surjective (Function.update (e (z,y)) i a)
    have hp : ∀ j, j ≠ i → e (w,x) j = e (z,y) j := by
      intro j hj
      rw [hx, Function.update_of_ne hj]
    have ha : e (w,x) i = a := by rw [hx, Function.update_self]
    have he : (w,x) = (z,shiftLetters N (-f) y) ↔ a = e (z,shiftLetters N (-f) y) i := by
      constructor
      · intro hxy
        rw [← ha, hxy]
      · intro hi
        apply e.injective
        funext j
        by_cases hj : j = i
        · subst j
          exact ha.trans hi
        · exact (hp j hj).trans (passive z y j hj).symm
    have hc := congrArg (fun B : Matrix ((P × W) × (I → Fin N)) ((P × W) × (I → Fin N)) ℂ =>
      B ((p,w),x) ((p,z),y)) h
    simp only [← he]
    have hjoint : jointShift e i M (w,x) (z,y) = M a (e (z,y) i) := by
      rw [jointShift, Matrix.submatrix_apply, liftOne_apply, if_pos hp, ha]
    simpa [boxRegister, hjoint, hn, Matrix.one_apply] using hc
  · intro column
    apply Matrix.ext
    rintro ⟨⟨p,w⟩,x⟩ ⟨⟨q,z⟩,y⟩
    by_cases hp : p = q
    · subst q
      have he : (w,x) = (z,shiftLetters N (-f) y) ↔
          (∀ j, j ≠ i → e (w,x) j = e (z,y) j) ∧
            e (w,x) i = e (z,shiftLetters N (-f) y) i := by
        constructor
        · intro hxy
          rw [hxy]
          exact ⟨passive z y, rfl⟩
        · rintro ⟨hs,hi⟩
          apply e.injective
          funext j
          by_cases hj : j = i
          · subst j
            exact hi
          · exact (hs j hj).trans (passive z y j hj).symm
      have step : jointShift e i M (w,x) (z,y) =
          if (w,x) = (z,shiftLetters N (-f) y) then 1 else 0 := by
        simp only [jointShift, Matrix.submatrix_apply, liftOne_apply, column, he, ite_and]
      simpa [boxRegister, hn, Matrix.one_apply] using step
    · simp [boxRegister, hn, hp]

end Q484.Corners
