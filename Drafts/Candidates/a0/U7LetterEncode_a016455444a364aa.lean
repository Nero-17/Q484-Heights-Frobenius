import Q484.Local.GridBlocks
import Q484.Tensor.UniformWave

namespace Q484.Local

theorem u7LetterEncode : ∀ {F I V D G : Type} [Field F] [DecidableEq I] [DecidableEq G]
    {m₀ s₀ : ℕ} (y : ℝ) (t : G → ℕ) (idx : I ≃ Σ g, Fin (t g))
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix (I × D) (I × D) (MvPolynomial V F))
    (off : ∀ (u : Q484.Tensor.waveDomain m₀ s₀ y) (i j : I × D),
      i.1 ≠ j.1 → raw u.1.1 u.1.2 i j = 0)
    (keep : I → Prop) [DecidablePred keep],
    let M := fun w : Q484.Tensor.waveDomain m₀ s₀ y × (V →₀ ℕ) =>
      fun i : I => Matrix.of fun k l : D =>
        if keep i then (raw w.1.1.1 w.1.1.2 (i,k) (i,l)).coeff w.2 else 0
    ∀ w : Q484.Tensor.waveDomain m₀ s₀ y × (V →₀ ℕ),
      let A := Matrix.of fun i j : I × D =>
        if keep j.1 then (raw w.1.1.1 w.1.1.2 i j).coeff w.2 else 0
      A = (Matrix.of fun i j : I × D =>
        if i.1 = j.1 then M w j.1 i.2 j.2 else 0) ∧
      A = Q484.Local.sumGrid (Q484.Local.gridBlockIndex idx D)
        (fun g => Matrix.of fun i j : Fin (t g) × D =>
          if i.1 = j.1 then M w (idx.symm ⟨g,j.1⟩) i.2 j.2 else 0) ∧
      (∀ g, (∀ i : Fin (t g), ¬ keep (idx.symm ⟨g,i⟩)) →
        Q484.Local.gridBlockRestrict idx A g = 0) := by
  intro F I V D G _ _ _ m₀ s₀ y t idx raw off keep _
  intro M w A
  have h : A = (Matrix.of fun i j : I × D =>
      if i.1 = j.1 then M w j.1 i.2 j.2 else 0) := by
    ext ⟨i,k⟩ ⟨j,l⟩ : 2
    by_cases hij : i = j
    · subst i
      simp [A, M]
    · simp [A, hij, off w.1 (i,k) (j,l) hij]
  refine ⟨h, h.trans (gridPointBlocks idx (fun i k l => M w i k l)), ?_⟩
  intro g bad
  ext i j : 2
  simp [gridBlockRestrict, A, bad j.1]

end Q484.Local
