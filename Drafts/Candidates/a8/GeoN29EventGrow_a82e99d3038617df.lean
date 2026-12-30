import GeoN29AdjacentUnit
import GeoN29EventRead

namespace Q484.Height.GeoN29
open Filter

theorem eventGrow : ∀ {L S : Type} [Field L]
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (s : S) (a : S → L) (B : S → Matrix (Fin 2) (Fin 2) L)
    (G : L → Matrix (Fin 2) (Fin 2) L)
    (X Y U : Matrix (Fin 2) (Fin 2) L)
    (square : ∀ᶠ m : ℕ in Filter.atTop, ∀ j : J m,
      A m j * G (-(a s)) * X = Y * (A m j * G (-(a s))))
    (read : ∀ᶠ m : ℕ in Filter.atTop, ∀ j : J m,
      A m j * G (-(a s)) = U ^ m * (B s * G (-(a s))))
    (n : ℕ) (j₀ : J n) (unitU : IsUnit U) (unitG : IsUnit (G (-(a s))))
    (seed : IsUnit (A n j₀))
    (step : ∀ m (j : J m), ∃ l : J (m+1), A (m+1) l = U * A m j),
    Commute Y U ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ j : J m, ∃ l : J (m + 1),
      IsUnit (A m j * G (-(a s))) ∧ A (m + 1) l = U * A m j ∧
      A m j * G (-(a s)) * X = Y * (A m j * G (-(a s))) ∧
      A m j * G (-(a s)) = U ^ m * (B s * G (-(a s))) := by
  intro L S _ J A s a B G X Y U square read n j₀ unitU unitG seed step
  exact eventRead J A s a B G X Y U square read
    (adjacentUnit J A U (G (-(a s))) n j₀ unitU unitG seed step)

end Q484.Height.GeoN29
