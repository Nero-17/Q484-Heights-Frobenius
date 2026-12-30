import Q484.Unnumbered.SixOutside
import Q484.Unnumbered.SixVandermonde

namespace Q484.Tensor
open Q484.Stopping
local notation "I₃" => Fin 3 × Fin 3

def u26Sym (N : ℕ) : AddSubgroup (I₃ → ZMod N) where
  carrier := {x | ∀ i j, x (i,j) = x (j,i)}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i j
    exact congrArg₂ (· + ·) (hx i j) (hy i j)
  neg_mem' := by
    intro x hx i j
    exact congrArg Neg.neg (hx i j)

