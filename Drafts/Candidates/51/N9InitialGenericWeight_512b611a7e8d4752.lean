import Mathlib

theorem Q484.Local.n9InitialGenericWeight : ∀ {Y : Type} [TopologicalSpace Y] [QuasiSober Y] [DecidableEq Y]
    (W : Set Y) (hw : IsClosed W) (hi : IsIrreducible W),
    let η := hi.genericPoint
    let P₀ : Finset Y := {η}
    let m₀ : Y → ℕ := fun q => if q = η then 1 else 0
    closure ({η} : Set Y) = W ∧
    (∀ y, y ∈ W ↔ ∃ p ∈ P₀, y ∈ closure ({p} : Set Y)) ∧
    (∀ q, q ∈ P₀ ↔ 0 < m₀ q) ∧
    (∀ d : Y → ℕ, (∑ p ∈ P₀, m₀ p * d p) = d η) ∧
    ∀ (P : ℕ → Finset Y) (m : ℕ → Y → ℕ), P 0 = P₀ → m 0 = m₀ →
      ∀ d : Y → ℕ, (∑ p ∈ P 0, m 0 p * d p) = d η := by
  intro Y inst sober dec W hw hi η P₀ m₀
  have hη : closure ({η} : Set Y) = W := hi.closure_genericPoint hw
  have hsum : ∀ d : Y → ℕ, (∑ p ∈ P₀, m₀ p * d p) = d η := by
    intro d
    simp [P₀, m₀]
  refine ⟨hη, ?_, ?_, hsum, ?_⟩
  · intro y
    simp [P₀, hη]
  · intro q
    by_cases h : q = η <;> simp [P₀, m₀, h]
  · intro P m hP hm d
    rw [hP, hm]
    exact hsum d
