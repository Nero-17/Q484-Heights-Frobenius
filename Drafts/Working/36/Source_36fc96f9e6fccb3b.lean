import Mathlib
namespace JTShiftRare

theorem bench18_B26 {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (B : Finset G) (k : ℕ) (p : ℝ)
    (h : (B.card : ℝ) / Fintype.card G ≤ p) :
    (Fintype.card {x : Fin k → G // ∀ i, x i ∈ B} : ℝ) /
      Fintype.card (Fin k → G) ≤ p ^ k := by
  classical
  let e : {x : Fin k → G // ∀ i, x i ∈ B} ≃ (Fin k → ↥B) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) h k
end JTShiftRare
