import Mathlib

theorem Q484.Local.n9ParentHstepDifference :
∀ {Y H : Type} (fs : List H) (P : ℕ → Finset Y) (d : Y → ℕ)
    (N : ℕ) (M : ℕ → Y → ℕ → ℤ)
    (hzero : ∀ i < fs.length, ∀ p ∈ P i, M i p 0 = 0)
    (hone : ∀ i < fs.length, ∀ p ∈ P i, M i p 1 = (d p : ℤ))
    (hdiff : ∀ i < fs.length, ∀ p ∈ P i, ∀ t : ℕ, t + 2 ≤ N →
      M i p (t+2) + M i p t = 2 * M i p (t+1) + 2 * (d p : ℤ)),
    (∀ i < fs.length, ∀ p ∈ P i, ∀ t : ℕ, t ≤ N →
      M i p t = (t : ℤ)^2 * (d p : ℤ)) ∧
    (∀ i < fs.length, ∀ p ∈ P i, M i p N = ((N^2 * d p : ℕ) : ℤ)) := by
  intro Y H fs P d N M hzero hone hdiff
  have quad : ∀ i < fs.length, ∀ p ∈ P i, ∀ t : ℕ, t ≤ N →
      M i p t = (t : ℤ)^2 * (d p : ℤ) := by
    intro i hi p hp t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      match t with
      | 0 => simp [hzero i hi p hp]
      | 1 => simp [hone i hi p hp]
      | t + 2 =>
        have step := hdiff i hi p hp t ht
        rw [ih t (by omega) (by omega), ih (t+1) (by omega) (by omega)] at step
        push_cast at step ⊢
        linear_combination step
  refine ⟨quad, ?_⟩
  intro i hi p hp
  rw [quad i hi p hp N le_rfl]
  push_cast
  <;> rfl
