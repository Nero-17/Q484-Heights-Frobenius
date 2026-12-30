import Mathlib

theorem Q484.Local.n9ParentCartierPairing : ∀ {Y H A : Type} [AddCommMonoid A] (fs : List H)
    (P : ℕ → Finset Y) (C : ℕ → Y → Finset Y) (l : ℕ → Y → Y → ℕ)
    (d : Y → ℕ) (N : ℕ) (M : ℕ → Y → ℕ → ℤ)
    (basisCycle : Y → A) (pairing : A →+ ℤ)
    (hchildren : ∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p)
    (hlocal : ∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q)
    (hquad : ∀ i < fs.length, ∀ p ∈ P i, M i p N = ((N^2 * d p : ℕ) : ℤ))
    (hcut : ∀ i, ∀ hi : i < fs.length, ∀ p ∈ P i,
      ∃ (X : AlgebraicGeometry.Scheme.{0}) (j : X → Y)
        (x : ↥(C i p) → X)
        (g : ∀ q : ↥(C i p), ↥(X.presheaf.stalk (x q)))
        (sectionGerm : H → ∀ q : ↥(C i p), ↥(X.presheaf.stalk (x q))),
        (∀ q : ↥(C i p), j (x q) = q.val) ∧
        (∀ q : ↥(C i p), g q = sectionGerm (fs.get ⟨i, hi⟩) q) ∧
        (∀ q : ↥(C i p), Function.Injective (fun z : ↥(X.presheaf.stalk (x q)) => z * g q)) ∧
        (∀ q : ↥(C i p), l i p q.val = (Ring.ord ↥(X.presheaf.stalk (x q)) (g q)).toNat) ∧
        (∀ q : ↥(C i p), pairing (basisCycle (j (x q))) = (d q.val : ℤ)) ∧
        M i p N = pairing (∑ q : ↥(C i p),
          (Ring.ord ↥(X.presheaf.stalk (x q)) (sectionGerm (fs.get ⟨i, hi⟩) q)).toNat •
            basisCycle (j (x q)))),
    ∀ i < fs.length, ∀ p ∈ P i,
      M i p N = ((∑ q ∈ C i p, l i p q * d q : ℕ) : ℤ) ∧
      (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p := by
  classical
  intro Y H A _ fs P C l d N M basisCycle pairing hchildren hlocal hquad hcut i hi p hp
  obtain ⟨X, j, x, g, sectionGerm, _, hg, _, hl, hd, hpair⟩ := hcut i hi p hp
  have hsum : M i p N = ((∑ q ∈ C i p, l i p q * d q : ℕ) : ℤ) := by
    rw [hpair, map_sum, Nat.cast_sum]
    rw [← Finset.sum_attach (C i p) (fun q => ((l i p q * d q : ℕ) : ℤ))]
    change (∑ q : ↥(C i p), pairing
      ((Ring.ord ↥(X.presheaf.stalk (x q)) (sectionGerm (fs.get ⟨i, hi⟩) q)).toNat •
        basisCycle (j (x q)))) = ∑ q : ↥(C i p), ((l i p q.val * d q.val : ℕ) : ℤ)
    apply Finset.sum_congr rfl
    intro q _
    rw [map_nsmul, hd q, ← hg q, hl q, nsmul_eq_mul, Nat.cast_mul]
  refine ⟨hsum, ?_⟩
  have hsub : C i p ⊆ P (i+1) := by
    intro q hq
    exact (hchildren i hi q).mpr ⟨p, hp, hq⟩
  have heq : (∑ q ∈ C i p, l i p q * d q) = ∑ q ∈ P (i+1), l i p q * d q := by
    apply Finset.sum_subset hsub
    intro q _ hq
    have hz : l i p q = 0 := by
      by_contra hn
      exact hq ((hlocal i hi p hp q).mpr (Nat.pos_of_ne_zero hn))
    rw [hz, zero_mul]
  rw [← heq]
  exact_mod_cast hsum.symm.trans (hquad i hi p hp)
