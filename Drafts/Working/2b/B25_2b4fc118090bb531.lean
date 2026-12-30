import Mathlib
namespace Q484.JTShiftTranslate

theorem bench18_B25 {H G : Type*} [AddGroup H] [AddGroup G] (f : H →+ G) (hf : Function.Surjective f) (a b : G) :
    Nat.card {x : H // f x + a = b} = Nat.card ↥f.ker := by
  obtain ⟨y, hy⟩ := hf (b - a)
  refine Nat.card_congr {
    toFun := fun x => ⟨x.val - y, by
      change f (x.val - y) = 0
      rw [map_sub, hy, sub_eq_zero]
      exact eq_sub_iff_add_eq.mpr x.property⟩
    invFun := fun x => ⟨x.val + y, by
      have hx : f x.val = 0 := x.property
      rw [map_add, hx, zero_add, hy, sub_add_cancel]⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun x => Subtype.ext (add_sub_cancel_right _ _) }
end Q484.JTShiftTranslate
