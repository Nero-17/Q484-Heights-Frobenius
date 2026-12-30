import Q484.TraceNext.LiftLocal
import Q484.Smooth.ShiftLetters

namespace Q484.TraceNext
open Q484.Smooth
open scoped Classical

theorem earlyN5JointRegister54 {T I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    (e : T ≃ (I → Fin N)) (i : I) (u : ℤ)
    (M : Matrix (Fin N) (Fin N) ℂ)
    (column : ∀ x y, M x y = if x = cyclicIndex y (-u) then 1 else 0) :
    let f : I → ℤ := fun j => if j = i then u else 0
    ∀ x y : I → Fin N, jointShift e i M (e.symm x) (e.symm y) =
      if x = shiftLetters N (-f) y then 1 else 0 := by
  intro f x y
  have passive (j : I) (hj : j ≠ i) : shiftLetters N (-f) y j = y j := by
    change cyclicIndex (y j) (-(f j)) = y j
    simp only [f, if_neg hj, neg_zero]
    apply Fin.ext
    change (((((y j).val : ℤ) + 0) % (N : ℤ)).toNat) = (y j).val
    rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have active : shiftLetters N (-f) y i = cyclicIndex (y i) (-u) := by
    change cyclicIndex (y i) (-(f i)) = _
    simp [f]
  change ((jointShift e i M).submatrix e.symm e.symm) x y = _
  rw [jointShift_back, liftOne_apply, column]
  by_cases h : x = shiftLetters N (-f) y
  · subst x
    rw [if_pos passive, if_pos active, if_pos rfl]
  · rw [if_neg h]
    split
    · rename_i hp
      apply if_neg
      intro hi
      apply h
      funext j
      by_cases hj : j = i
      · subst j
        exact hi.trans active.symm
      · exact (hp j hj).trans (passive j hj).symm
    · rfl

end Q484.TraceNext
