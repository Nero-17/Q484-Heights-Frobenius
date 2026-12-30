import Mathlib

namespace Q484.Height.GeoN29

theorem adjacentUnit : ∀ {L : Type} [Field L] (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
(U G : Matrix (Fin 2) (Fin 2) L) (n : ℕ) (j₀ : J n),
IsUnit U → IsUnit G → IsUnit (A n j₀) →
(∀ m (j : J m), ∃ l : J (m+1), A (m+1) l = U * A m j) →
∀ N : ℕ, ∃ m ≥ N, ∃ j : J m, ∃ l : J (m+1), IsUnit (A m j * G) ∧ A (m+1) l = U * A m j := by
  intro L _ J A U G n j₀ hU hG seed step N
  have grow (d : ℕ) : ∃ j : J (n + d), IsUnit (A (n + d) j) := by
    induction d with
    | zero => exact ⟨j₀, seed⟩
    | succ d ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨l, hl⟩ := step (n + d) j
      refine ⟨l, ?_⟩
      change IsUnit (A ((n + d) + 1) l)
      rw [hl]
      exact hU.mul hj
  obtain ⟨j, hj⟩ := grow N
  obtain ⟨l, hl⟩ := step (n + N) j
  exact ⟨n + N, Nat.le_add_left N n, j, l, hj.mul hG, hl⟩

end Q484.Height.GeoN29
