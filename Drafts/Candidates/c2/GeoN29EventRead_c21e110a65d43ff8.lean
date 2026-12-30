import Mathlib

namespace Q484.Height.GeoN29

open Filter

theorem eventRead {L S : Type} [Field L]
    (J : ℕ → Type) (A : ∀ m, J m → Matrix (Fin 2) (Fin 2) L)
    (s : S) (a : S → L) (B : S → Matrix (Fin 2) (Fin 2) L)
    (G : L → Matrix (Fin 2) (Fin 2) L)
    (X Y U : Matrix (Fin 2) (Fin 2) L)
    (square : ∀ᶠ m : ℕ in atTop, ∀ j : J m,
      A m j * G (-(a s)) * X = Y * (A m j * G (-(a s))))
    (read : ∀ᶠ m : ℕ in atTop, ∀ j : J m,
      A m j * G (-(a s)) = U ^ m * (B s * G (-(a s))))
    (grow : ∀ N : ℕ, ∃ m ≥ N, ∃ j : J m, ∃ l : J (m + 1),
      IsUnit (A m j * G (-(a s))) ∧ A (m + 1) l = U * A m j) :
    Commute Y U ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ j : J m, ∃ l : J (m + 1),
      IsUnit (A m j * G (-(a s))) ∧ A (m + 1) l = U * A m j ∧
      A m j * G (-(a s)) * X = Y * (A m j * G (-(a s))) ∧
      A m j * G (-(a s)) = U ^ m * (B s * G (-(a s))) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (square.and read)
  have selectAt (N : ℕ) := grow (max n N)
  constructor
  · obtain ⟨m, hm, j, l, unit, step⟩ := selectAt 0
    have bound : n ≤ m := le_trans (le_max_left _ _) hm
    have now := (hn m bound).1 j
    have later := (hn (m + 1) (Nat.le.step bound)).1 l
    rw [step, mul_assoc U (A m j), mul_assoc U _ X, now] at later
    apply unit.mul_right_cancel
    change Y * U * _ = U * Y * _
    simpa only [mul_assoc] using later.symm
  · intro N
    obtain ⟨m, hm, j, l, unit, step⟩ := selectAt N
    obtain ⟨hs, hr⟩ := hn m (le_trans (le_max_left _ _) hm)
    exact ⟨m, le_trans (le_max_right _ _) hm, j, l, unit, step, hs j, hr j⟩

end Q484.Height.GeoN29
