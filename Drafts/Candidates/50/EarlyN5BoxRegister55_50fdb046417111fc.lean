import Q484.Corners.BoxReorder
import Q484.TraceNext.LiftLocal
import Q484.Smooth.BlockFlatten

namespace Q484.Corners
open Q484.TraceNext Q484.Smooth
open scoped Classical

theorem earlyN5BoxRegister55 {P W I K : Type} [Nonempty P] [DecidableEq P] [DecidableEq W]
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {N : ℕ} [NeZero N] (e : (W × (I → Fin N)) ≃ (K → Fin N))
    (i : K) (M : Matrix (Fin N) (Fin N) ℂ) (f : I → ℤ) :
    boxRegister P (jointShift e i M) = blockShiftLetter N (P × W) f ↔
      ∀ (w z : W) (x y : I → Fin N),
        (if (∀ j, j ≠ i → e (w,x) j = e (z,y) j)
          then M (e (w,x) i) (e (z,y) i) else 0) =
        if (w,x) = (z,shiftLetters N (-f) y) then 1 else 0 := by
  have hn := blockShiftLetter_neg N (P × W) (-f)
  rw [neg_neg] at hn
  constructor
  · intro h w z x y
    obtain ⟨p⟩ := ‹Nonempty P›
    have a := congrArg (fun A : Matrix ((P × W) × (I → Fin N)) ((P × W) × (I → Fin N)) ℂ =>
      A ((p,w),x) ((p,z),y)) h
    simpa [boxRegister, jointShift, liftOne_apply, hn, Matrix.one_apply] using a
  · intro h
    apply Matrix.ext
    rintro ⟨⟨p,w⟩,x⟩ ⟨⟨q,z⟩,y⟩
    by_cases hp : p = q
    · subst q
      simpa [boxRegister, jointShift, liftOne_apply, hn, Matrix.one_apply] using h w z x y
    · simp [boxRegister, hn, Matrix.one_apply, hp]

end Q484.Corners
