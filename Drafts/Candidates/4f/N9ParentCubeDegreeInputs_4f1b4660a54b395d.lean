import Mathlib

theorem Q484.Local.n9ParentCubeDegreeInputs :
∀ {Y H : Type} (fs : List H) (P : ℕ → Finset Y) (d : Y → ℕ)
    (N : ℕ) (G : ℕ → Y → Type) [∀ i p, AddCommGroup (G i p)]
    (c : ∀ i p, ℤ → G i p) (deg : ∀ i p, G i p →+ ℤ)
    (hcube : ∀ i < fs.length, ∀ p ∈ P i, ∀ x y z : ℤ,
      c i p (x+y+z) + c i p x + c i p y + c i p z =
        c i p (x+y) + c i p (x+z) + c i p (y+z))
    (hsymm : ∀ i < fs.length, ∀ p ∈ P i, c i p (-1) = c i p 1)
    (hdegree : ∀ i < fs.length, ∀ p ∈ P i, deg i p (c i p 1) = (d p : ℤ)),
    let M := fun i p (t : ℕ) => deg i p (c i p (t : ℤ))
    (∀ i < fs.length, ∀ p ∈ P i, M i p 0 = 0) ∧
    (∀ i < fs.length, ∀ p ∈ P i, M i p 1 = (d p : ℤ)) ∧
    (∀ i < fs.length, ∀ p ∈ P i, ∀ t : ℕ, t + 2 ≤ N →
      M i p (t+2) + M i p t = 2 * M i p (t+1) + 2 * (d p : ℤ)) := by
  intro Y H fs P d N G _ c deg hcube hsymm hdegree M
  have h0 : ∀ i < fs.length, ∀ p ∈ P i, deg i p (c i p 0) = 0 := by
    intro i hi p hp
    have h := congrArg (deg i p) (hcube i hi p hp 0 0 0)
    simp only [zero_add, map_add] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i hi p hp
    simpa only [M, Nat.cast_zero] using h0 i hi p hp
  · intro i hi p hp
    simpa only [M, Nat.cast_one] using hdegree i hi p hp
  · intro i hi p hp t _
    have h := congrArg (deg i p) (hcube i hi p hp ((t : ℤ) + 1) 1 (-1))
    rw [show (t : ℤ) + 1 + 1 + -1 = (t : ℤ) + 1 by ring,
        show (t : ℤ) + 1 + 1 = (t : ℤ) + 2 by ring,
        show (t : ℤ) + 1 + -1 = (t : ℤ) by ring,
        show (1 : ℤ) + -1 = 0 by ring, hsymm i hi p hp] at h
    simp only [map_add, h0 i hi p hp, hdegree i hi p hp] at h
    simp only [M, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith
