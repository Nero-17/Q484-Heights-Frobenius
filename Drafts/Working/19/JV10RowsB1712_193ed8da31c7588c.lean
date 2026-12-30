import Mathlib

namespace Q484.Tensor
open scoped BigOperators Classical

noncomputable def boxWord1712 {K E Register Shift : Type*}
    [Field K] [AddCommGroup E] [Module K E] (box : Submodule K E)
    (coupling : Bool → Module.End K box)
    (localShift : Register → Shift → Module.End K box)
    (word : List (Bool ⊕ (Register × Shift))) : Module.End K box :=
  (word.map (Sum.elim coupling (fun u => localShift u.1 u.2))).prod
