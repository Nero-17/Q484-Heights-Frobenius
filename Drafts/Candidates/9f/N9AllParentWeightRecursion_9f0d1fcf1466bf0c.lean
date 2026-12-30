import Mathlib

theorem Q484.Local.n9AllParentWeightRecursion : ∀ {Y H : Type} [DecidableEq Y] (fs : List H)
    (P : ℕ → Finset Y) (C : ℕ → Y → Finset Y) (l : ℕ → Y → Y → ℕ)
    (m₀ : Y → ℕ) (hinit : ∀ q, q ∈ P 0 ↔ 0 < m₀ q)
    (hchildren : ∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p)
    (hlocal : ∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q),
    ∃ m : ℕ → Y → ℕ, m 0 = m₀ ∧
      (∀ q, q ∈ P 0 ↔ 0 < m 0 q) ∧
      (∀ i < fs.length, ∀ q, m (i+1) q =
        ∑ p ∈ (P i).filter (fun p => q ∈ C i p), m i p * l i p q) ∧
      (∀ i < fs.length, ∀ q ∈ P (i+1), m (i+1) q =
        ∑ p ∈ P i, m i p * l i p q) ∧
      (∀ i < fs.length, ∀ q, q ∉ P (i+1) → m (i+1) q = 0) := by
  intro Y H _ fs P C l m₀ hinit hchildren hlocal
  let m : ℕ → Y → ℕ := Nat.rec (motive := fun _ => Y → ℕ) m₀
    (fun i prev q => ∑ p ∈ (P i).filter (fun p => q ∈ C i p), prev p * l i p q)
  have hrec : ∀ i q, m (i+1) q =
      ∑ p ∈ (P i).filter (fun p => q ∈ C i p), m i p * l i p q := by
    intro i q
    rfl
  refine ⟨m, rfl, hinit, fun i _ q => hrec i q, ?_, ?_⟩
  · intro i hi q _
    rw [hrec i q]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hz : l i p q = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr
        ⟨hp, (hlocal i hi p hp q).mpr (Nat.pos_of_ne_zero h)⟩)
    rw [hz, mul_zero]
  · intro i hi q hq
    rw [hrec i q]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hpi, hqp⟩ := Finset.mem_filter.mp hp
    exact (hq ((hchildren i hi q).mpr ⟨p, hpi, hqp⟩)).elim
