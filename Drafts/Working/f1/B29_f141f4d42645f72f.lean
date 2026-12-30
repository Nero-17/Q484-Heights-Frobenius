import Mathlib
namespace Q484.JAppEarly

theorem bench18_B29 {N : ℕ} [NeZero N]
    (S : AddSubgroup (Fin 3 → Fin 3 → ZMod N)) (proper : S ≠ ⊤)
    (diagonal : ∀ i : Fin 3, Pi.single i (Pi.single i (1 : ZMod N)) ∈ S)
    (symmetric : ∀ i j : Fin 3,
      Pi.single i (Pi.single j (1 : ZMod N)) +
      Pi.single j (Pi.single i (1 : ZMod N)) ∈ S) :
    ∃ c : Fin 3 → Fin 3 → ZMod N, (∀ i, c i i = 0) ∧
      (∀ i j, c j i = -c i j) ∧ (∃ i j, c i j ≠ 0) ∧
      ∀ x ∈ S, (∑ i, ∑ j, c i j * x i j) = 0 := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.JAppEarly
