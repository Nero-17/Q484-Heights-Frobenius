import Q484.Corners.BlockShift
import Q484.Compression.BoxAlphabet

namespace Q484.Corners
open Q484.Compression Q484.Smooth

theorem earlyN5ShiftColumn49 {T Y W R L V : Type}
    [Fintype T] [Fintype Y] [Fintype W] [DecidableEq T] [DecidableEq Y] [DecidableEq W] [Fintype R] [DecidableEq R]
    {N : ℕ} [NeZero N] [AddCommGroup V] [Module ℂ V]
    (basis : Module.Basis (((T × Y) × W) × (R → Fin N)) ℂ V)
    (B : L → (R → Fin N) → Matrix ((T × Y) × W) ((T × Y) × W) ℂ)
    (F : Matrix (W × (R → Fin N)) (W × (R → Fin N)) ℂ)
    (A : Module.End ℂ V) (f : R → ℤ) :
    let e := boxEquiv T Y W (R → Fin N)
    (LinearMap.toMatrix basis basis A = boxAlphabet N B (.inl F) ↔
      ∀ i j, basis.repr (A (basis (e j))) (e i) =
        registerShift T (registerShift Y F) i j) ∧
    (∀ w z : W, ∀ i j : R → Fin N,
      blockShiftLetter N W f (w,i) (z,j) =
        if (w,i) = (z,shiftLetters N (-f) j) then 1 else 0) := by
  intro e
  have entry (i j : T × Y × W × (R → Fin N)) :
      boxAlphabet N B (.inl F) (e i) (e j) =
        registerShift T (registerShift Y F) i j := by
    rcases i with ⟨t,y,w,i⟩
    rcases j with ⟨a,b,z,j⟩
    by_cases ht : t = a <;> by_cases hy : y = b <;>
      simp [boxAlphabet, e, boxEquiv, registerShift, ht, hy]
  constructor
  · constructor
    · intro h i j
      rw [← entry, ← h, LinearMap.toMatrix_apply]
    · intro h
      ext i j
      obtain ⟨a,rfl⟩ := e.surjective i
      obtain ⟨b,rfl⟩ := e.surjective j
      rw [LinearMap.toMatrix_apply, entry, h]
  · intro w z i j
    have hn := blockShiftLetter_neg N W (-f)
    rw [neg_neg] at hn
    rw [hn, Matrix.submatrix_apply, Matrix.one_apply]
    rfl

end Q484.Corners
