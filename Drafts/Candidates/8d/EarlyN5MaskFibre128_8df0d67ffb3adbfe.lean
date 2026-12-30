import EarlyN5MaskSupport127
namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5MaskFibre128 {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ Q W Λ F : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Q] [DecidableEq Q] [∀ i, NeZero (N * q i)]
    (u : BoxInputs Ξ X D κ (Q × W) k m J d₀ N full q)
    (lab : Λ ≃ (↥full → u.Λ) × Q)
    (fr₀ : W × (Fin k → Fin N) ≃ F) (fr : W × (Fin k → Fin N) ≃ F)
    (l : Bool → Ξ) (mask : Bool → Finset (Fin k))
    (hl : ∀ b, u.letter (l b) = Sum.inr (mask b))
    (bad : Finset ((Q × W) × (Fin k → Fin N)))
    (agree : let ρ := fr₀.trans fr.symm
             ∀ (w : Q × W) (i : Fin k → Fin N), (w,i) ∉ bad →
             ∀ a, u.x (l false) (mask false) (ρ (w.2,i)).2 (w.1,(ρ (w.2,i)).1) a =
               u.x (l true) (mask true) (ρ (w.2,i)).2 (w.1,(ρ (w.2,i)).1) a) :
    letI := u.finΛ
    letI := u.decΛ
    (Finset.univ.filter (fun y =>
      (u.R * (u.data.1 (l false) - u.data.1 (l true)) * u.C).col y ≠ 0)).card ≤
      Fintype.card (RetainedBox full m J × (↥full → u.Λ)) * bad.card := by
  letI := u.finΛ
  letI := u.decΛ
  have transport := earlyN5MaskSupport127 u lab fr₀ fr l mask hl
  dsimp only at transport agree
  rw [transport.2]
  let e := Equiv.prodAssoc (RetainedBox full m J × (↥full → u.Λ)) (Q × W) (Fin k → Fin N)
  rw [← Finset.card_univ, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn e
  · rintro ⟨⟨b,w⟩,i⟩ hy
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    change (w,i) ∈ bad
    by_contra h
    apply (Finset.mem_filter.mp hy).2
    funext j
    rcases j with ⟨⟨a,v⟩,r⟩
    by_cases hi : r = i
    · subst r
      by_cases hw : v = w
      · subst v
        have hag := agree w i h
        simp only [Equiv.trans_apply] at hag
        simp [Matrix.col, Matrix.sub_apply, boxAlphabet, spectatorAction, Matrix.blockDiagonal_apply, hag]
      · simp [Matrix.col, Matrix.sub_apply, boxAlphabet, spectatorAction, Matrix.blockDiagonal_apply, hw]
    · simp [Matrix.col, Matrix.sub_apply, boxAlphabet, Matrix.blockDiagonal_apply, hi]
  · exact e.injective.injOn
end Q484.Compression.BoxInputs
