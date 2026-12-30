import Mathlib

theorem Q484.Local.n9ChildLengthZeroExtension : ∀ {Y H : Type} (fs : List H) (P : ℕ → Finset Y) (C : ℕ → Y → Finset Y)
    (length : ∀ i : Fin fs.length, ∀ p : ↥(P i.val), ↥(C i.val p.val) → ℕ)
    (hpos : ∀ i p q, 0 < length i p q),
    ∃ l : ℕ → Y → Y → ℕ,
      (∀ i : Fin fs.length, ∀ p : ↥(P i.val), ∀ q : ↥(C i.val p.val),
        l i.val p.val q.val = length i p q) ∧
      (∀ i p q, ¬ (i < fs.length ∧ p ∈ P i ∧ q ∈ C i p) → l i p q = 0) ∧
      (∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q) := by
  classical
  intro Y H fs P C length hpos
  let l : ℕ → Y → Y → ℕ := fun i p q =>
    if h : i < fs.length ∧ p ∈ P i ∧ q ∈ C i p then
      length ⟨i, h.1⟩ ⟨p, h.2.1⟩ ⟨q, h.2.2⟩
    else 0
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i p q
    exact dif_pos (show i.val < fs.length ∧ p.val ∈ P i.val ∧
      q.val ∈ C i.val p.val from ⟨i.property, p.property, q.property⟩)
  · intro i p q h
    exact dif_neg h
  · intro i hi p hp q
    constructor
    · intro hq
      unfold l
      rw [dif_pos (show i < fs.length ∧ p ∈ P i ∧ q ∈ C i p from ⟨hi, hp, hq⟩)]
      exact hpos _ _ _
    · intro hq
      by_contra hn
      have h : ¬ (i < fs.length ∧ p ∈ P i ∧ q ∈ C i p) := fun h => hn h.2.2
      unfold l at hq
      rw [dif_neg h] at hq
      exact (Nat.lt_irrefl 0) hq
