import Q484.Compression.LocalShift
import Q484.Smooth.BlockFlatten

namespace Q484.Compression
open Q484.Smooth

theorem earlyN5IdealColumn53 {T Y W X V Register Shift : Type}
    [DecidableEq T] [DecidableEq Y] [DecidableEq W]
    [AddCommGroup V] [Module ℂ V] {N k count : ℕ} [NeZero N]
    (basis : Module.Basis X ℂ V)
    (e : (T × Y × W × (Fin k → Fin N)) ≃ X)
    (Q : Fin count → (Bool ⊕ (Register × Shift)) → Module.End ℂ V)
    (B : Fin count → (Bool ⊕ (Register × Shift)) →
      Matrix (T × Y × W × (Fin k → Fin N)) (T × Y × W × (Fin k → Fin N)) ℂ)
    (right : ∀ j l x y, basis.repr (Q j l (basis (e y))) (e x) = B j l x y)
    (j : Fin count) (a : Register × Shift) (f : Fin k → ℤ) :
    B j (.inr a) = registerShift T (registerShift Y (blockShiftLetter N W f)) ↔
      ∀ (t : T) (y : Y) (w : W) (z : Fin k → Fin N),
        Q j (.inr a) (basis (e (t,y,w,z))) =
          basis (e (t,y,w,shiftLetters N (-f) z)) := by
  have hn := blockShiftLetter_neg N W (-f)
  rw [neg_neg] at hn
  have entry (t u : T) (y v : Y) (w p : W) (z q : Fin k → Fin N) :
      registerShift T (registerShift Y (blockShiftLetter N W f)) (t,y,w,z) (u,v,p,q) =
        basis.repr (basis (e (u,v,p,shiftLetters N (-f) q))) (e (t,y,w,z)) := by
    classical
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    simp [registerShift, hn, Matrix.one_apply, ite_and, eq_comm]
  constructor
  · intro h u v p q
    apply basis.repr.injective
    apply Finsupp.ext
    intro x
    obtain ⟨⟨t,y,w,z⟩,rfl⟩ := e.surjective x
    rw [right, h, entry]
  · intro h
    apply Matrix.ext
    rintro ⟨t,y,w,z⟩ ⟨u,v,p,q⟩
    rw [← right j (.inr a), h, entry]

end Q484.Compression
