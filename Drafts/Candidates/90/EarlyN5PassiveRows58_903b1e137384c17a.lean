import EarlyN5TerminalRows52

namespace Q484.Compression
open scoped Classical

theorem earlyN5PassiveRows58 {σ Z : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Z] [DecidableEq Z] (full : Finset σ) (m J T k L d : ℕ)
    (hd : 0 < (fullᶜ).card) (dim : (fullᶜ).card ≤ k * L * d)
    (width : full.card * (m-1) ≤ T)
    (U C M D : Z → Matrix (RetainedBox full m J) (RetainedBox full m J) ℂ)
    (inner : ∀ z (i j : RetainedBox full m J), blockDegree fullᶜ i.val.val + full.card * (m-1) < J →
      U z i j = (C z * M z * D z) i j) :
    let defect := Matrix.blockDiagonal U -
      Matrix.blockDiagonal C * Matrix.blockDiagonal M * Matrix.blockDiagonal D
    ∃ bad : Finset (RetainedBox full m J × Z),
      J * bad.card ≤ k * L * d * T * Fintype.card (RetainedBox full m J × Z) ∧
      Function.support defect.row ⊆ bad ∧ defect.rank ≤ bad.card := by
  intro defect
  have rows : ∀ i j : RetainedBox full m J × Z,
      blockDegree fullᶜ i.1.val.val + T < J →
      Matrix.blockDiagonal U i j =
        (Matrix.blockDiagonal C * Matrix.blockDiagonal M * Matrix.blockDiagonal D) i j := by
    intro i j hi
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul,
      Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
    rw [inner i.2 i.1 j.1 (lt_of_le_of_lt (Nat.add_le_add_left width _) hi)]
  obtain ⟨bad, size, support⟩ := earlyN5TerminalRows52 full m J T k L d hd dim
    (Matrix.blockDiagonal U)
    (Matrix.blockDiagonal C * Matrix.blockDiagonal M * Matrix.blockDiagonal D) rows
  exact ⟨bad, size, support, Matrix.rank_le_card_of_support_subset defect bad support⟩

end Q484.Compression
