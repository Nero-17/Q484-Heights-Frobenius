import Mathlib
namespace Q484.JTShiftTranslate

theorem bench18_B25 {H G : Type*} [AddGroup H] [AddGroup G] (f : H →+ G) (hf : Function.Surjective f) (a b : G) :
    Nat.card {x : H // f x + a = b} = Nat.card ↥f.ker := by

end Q484.JTShiftTranslate
