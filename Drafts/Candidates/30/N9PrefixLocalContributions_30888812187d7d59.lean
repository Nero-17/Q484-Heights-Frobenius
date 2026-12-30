import Mathlib

theorem Q484.Local.n9PrefixLocalContributions : ∀ {Y H : Type} [TopologicalSpace Y] (fs : List H) (cut : H → Set Y)
    (P : ℕ → Finset Y) (m : ℕ → Y → ℕ) (l : ℕ → Y → Y → ℕ)
    (C : ℕ → Y → Finset Y)
    (hinit : ∀ q, q ∈ P 0 ↔ 0 < m 0 q)
    (hchildren : ∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p)
    (hlocal : ∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q)
    (hgeom : ∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i, ∀ y,
      y ∈ closure ({p} : Set Y) ∩ cut (fs.get ⟨i, hi⟩) ↔
        ∃ q ∈ C i p, y ∈ closure ({q} : Set Y))
    (hon : ∀ i < fs.length, ∀ q ∈ P (i+1), m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
    (hoff : ∀ i < fs.length, ∀ q, q ∉ P (i+1) → m (i+1) q = 0),
    (∀ i ≤ fs.length, ∀ q, q ∈ P i ↔ 0 < m i q) ∧
    (∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q) ∧
    (∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i, ∀ y,
      y ∈ closure ({p} : Set Y) ∩ cut (fs.get ⟨i, hi⟩) ↔
        ∃ q, 0 < l i p q ∧ y ∈ closure ({q} : Set Y)) ∧
    (∀ i < fs.length, ∀ q, q ∉ P (i+1) → ∀ p ∈ P i, l i p q = 0) := by
  classical
  intro Y H _ fs cut P m l C hinit hchildren hlocal hgeom hon hoff
  have hzero : ∀ i < fs.length, ∀ q, q ∉ P (i+1) → ∀ p ∈ P i, l i p q = 0 := by
    intro i hi q hq p hp
    by_contra hn
    exact hq ((hchildren i hi q).mpr
      ⟨p, hp, (hlocal i hi p hp q).mpr (Nat.pos_of_ne_zero hn)⟩)
  have hrec : ∀ i < fs.length, ∀ q, m (i+1) q = ∑ p ∈ P i, m i p * l i p q := by
    intro i hi q
    by_cases hq : q ∈ P (i+1)
    · exact hon i hi q hq
    · rw [hoff i hi q hq]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      rw [hzero i hi q hq p hp, mul_zero]
  refine ⟨?_, hrec, ?_, hzero⟩
  · intro i
    induction i with
    | zero => exact fun _ => hinit
    | succ i ih =>
      intro hi q
      have hi' : i < fs.length := hi
      constructor
      · intro hq
        obtain ⟨p, hp, hchild⟩ := (hchildren i hi' q).mp hq
        rw [hrec i hi' q]
        exact lt_of_lt_of_le
          (Nat.mul_pos ((ih hi'.le p).mp hp) ((hlocal i hi' p hp q).mp hchild))
          (Finset.single_le_sum (f := fun r => m i r * l i r q) (fun _ _ => Nat.zero_le _) hp)
      · intro hq
        by_contra hout
        exact (ne_of_gt hq) (hoff i hi' q hout)
  · intro i hi p hp y
    rw [hgeom i hi p hp y]
    constructor
    · rintro ⟨q, hq, hy⟩
      exact ⟨q, (hlocal i hi p hp q).mp hq, hy⟩
    · rintro ⟨q, hq, hy⟩
      exact ⟨q, (hlocal i hi p hp q).mpr hq, hy⟩
