import Mathlib
namespace Q484.JTShiftTranslate

theorem bench18_B25 {H G : Type*} [AddGroup H] [AddGroup G] (f : H →+ G) (hf : Function.Surjective f) (a b : G) :
    Nat.card {x : H // f x + a = b} = Nat.card ↥f.ker := by

  obtain ⟨t, ht⟩ := hf (b - a)
  apply Nat.card_congr
  exact { toFun := fun x => ⟨x.val - t, by rw [AddMonoidHom.mem_ker, map_sub, ht, sub_eq_zero]; exact eq_sub_iff_add_eq.mpr x.property⟩
          invFun := fun x => ⟨x.val + t, by rw [map_add, show f x.val = 0 from x.property, zero_add, ht, sub_add_cancel]⟩
          left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
          right_inv := fun x => Subtype.ext (add_sub_cancel_right _ _) }
end Q484.JTShiftTranslate
