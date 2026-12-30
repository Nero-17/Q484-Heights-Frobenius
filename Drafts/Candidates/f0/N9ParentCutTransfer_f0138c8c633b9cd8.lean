import N9ParentCartierPairing
import N9ParentHstepDifference
import N9CartierDegreeTransfer

theorem Q484.Local.n9ParentCutTransfer : ∀ {Y H A : Type} [AddCommMonoid A] (fs : List H)
    (P : ℕ → Finset Y) (C : ℕ → Y → Finset Y) (l : ℕ → Y → Y → ℕ)
    (d : Y → ℕ) (N : ℕ) (M : ℕ → Y → ℕ → ℤ)
    (basisCycle : Y → A) (pairing : A →+ ℤ)
    (hchildren : ∀ i < fs.length, ∀ q, q ∈ P (i+1) ↔ ∃ p ∈ P i, q ∈ C i p)
    (hlocal : ∀ i < fs.length, ∀ p ∈ P i, ∀ q, q ∈ C i p ↔ 0 < l i p q)
    (m : ℕ → Y → ℕ) (a : ℕ) (hlen : fs.length ≤ a) (hN : 0 < N)
    (hon : ∀ i < fs.length, ∀ q ∈ P (i+1),
      m (i+1) q = ∑ p ∈ P i, m i p * l i p q)
    (hpoint : ∀ q ∈ P fs.length, d q = 1)
    (hzero : ∀ i < fs.length, ∀ p ∈ P i, M i p 0 = 0)
    (hone : ∀ i < fs.length, ∀ p ∈ P i, M i p 1 = (d p : ℤ))
    (hdiff : ∀ i < fs.length, ∀ p ∈ P i, ∀ t : ℕ, t + 2 ≤ N →
      M i p (t+2) + M i p t = 2 * M i p (t+1) + 2 * (d p : ℤ))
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
    (∀ i < fs.length, ∀ p ∈ P i, (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p) ∧
    (∑ q ∈ P fs.length, m fs.length q * d q) =
      (∑ p ∈ P 0, m 0 p * d p) * N^(2*fs.length) := by
  intro Y H A _ fs P C l d N M basisCycle pairing hchildren hlocal m a hlen hN hon hpoint hzero hone hdiff hcut
  have hquad := (Q484.Local.n9ParentHstepDifference fs P d N M hzero hone hdiff).2
  have hp := Q484.Local.n9ParentCartierPairing fs P C l d N M basisCycle pairing
    hchildren hlocal hquad hcut
  have hstep : ∀ i < fs.length, ∀ p ∈ P i,
      (∑ q ∈ P (i+1), l i p q * d q) = N^2 * d p :=
    fun i hi p h => (hp i hi p h).2
  exact ⟨hstep, (Q484.Local.n9CartierDegreeTransfer a fs.length N hlen hN P m l d
    hon hstep hpoint).1 fs.length le_rfl⟩
