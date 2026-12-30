import Mathlib

namespace Q484.Tensor

theorem earlyN5FiberComplement51 {X Label : Type} [Fintype X] [DecidableEq Label]
    (cell : X → Label) (label : Label) (box : Submodule ℂ (X → ℂ))
    (hbox : ∀ x, x ∈ box ↔ ∀ i, cell i ≠ label → x i = 0) :
    Module.finrank ℂ ((X → ℂ) ⧸ box) = Fintype.card {i : X // cell i ≠ label} := by
  let outside : (X → ℂ) →ₗ[ℂ] ({i : X // cell i ≠ label} → ℂ) :=
    LinearMap.pi (fun i => LinearMap.proj i.val)
  have hk : LinearMap.ker outside = box := by
    ext x
    rw [LinearMap.mem_ker, hbox]
    constructor
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
    · intro h
      funext i
      exact h i.val i.property
  have hs : Function.Surjective outside := by
    intro y
    refine ⟨fun i => if hi : cell i ≠ label then y ⟨i, hi⟩ else 0, ?_⟩
    funext i
    change (if hi : cell i.val ≠ label then y ⟨i.val, hi⟩ else 0) = y i
    rw [dif_pos i.property]
  rw [← hk, (outside.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_pi]

end Q484.Tensor
