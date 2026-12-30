import Mathlib

namespace Q484.Height.GeoN29

theorem stableCancel {L : Type} [Field L]
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (U V B G : Matrix (Fin 2) (Fin 2) L)
    (right : U * V = 1) (n : ℕ) (a : J n)
    (ha : V ^ n * A n a = B)
    (stable : ∀ m (j : J m), V ^ m * A m j = V ^ n * A n a) :
    ∀ m (j : J m), A m j * G = U ^ m * (B * G) := by
  intro m j
  have h := (stable m j).trans ha
  rw [← h, ← mul_assoc (U ^ m), ← mul_assoc (U ^ m), pow_mul_pow_eq_one m right, one_mul]

theorem stableEquivPower {L H : Type} [Field L] [AddCommGroup H] [Module L H]
    (f : H ≃ₗ[L] H) :
    ∀ m : ℕ, (f ^ m).toLinearMap = (f.toLinearMap : Module.End L H) ^ m := by
  intro m
  induction m with
  | zero => rw [pow_zero, pow_zero] <;> rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    change (f ^ m).toLinearMap * (f.toLinearMap : Module.End L H) = _
    rw [ih]

end Q484.Height.GeoN29
