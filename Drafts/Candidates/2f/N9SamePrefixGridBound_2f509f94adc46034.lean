import Mathlib
import N9PositiveSupportCount
import N9CartierDegreeTransfer

theorem Q484.Local.n9SamePrefixGridBound :
∀ {X Y H : Type} (ev : X → Y) (fs : List H) (a N : ℕ)
    (hlen : fs.length ≤ a) (hN : 0 < N) (S T : Finset X)
    (P : ℕ → Finset Y) (n : ℕ → Y → ℕ) (l : ℕ → Y → Y → ℕ) (d : Y → ℕ)
    (hinj : Function.Injective ev) (hsub : T ⊆ S)
    (hcover : ∀ x ∈ S, ev x ∈ P fs.length)
    (hpos : ∀ D ∈ P fs.length, 0 < n fs.length D)
    (hpoint : ∀ D ∈ P fs.length, d D = 1)
    (hrec : ∀ i < fs.length, ∀ D ∈ P (i+1),
      n (i+1) D = ∑ R ∈ P i, n i R * l i R D)
    (hstep : ∀ i < fs.length, ∀ R ∈ P i,
      (∑ D ∈ P (i+1), l i R D * d D) = N^2 * d R),
    T.card ≤ S.card ∧ S.card ≤ (∑ D ∈ P fs.length, n fs.length D) ∧
      S.card ≤ (∑ R ∈ P 0, n 0 R * d R) * N^(2*a) := by
  intro X Y H ev fs a N hlen hN S T P n l d hinj hsub hcover hpos hpoint hrec hstep
  obtain ⟨ht, hs, hp⟩ := Q484.Local.n9PositiveSupportCount ev S T (P fs.length)
    (n fs.length) hinj hsub hcover hpos
  have hbound := (Q484.Local.n9CartierDegreeTransfer a fs.length N hlen hN
    P n l d hrec hstep hpoint).2
  exact ⟨ht, hs.trans hp, (hs.trans hp).trans hbound⟩
