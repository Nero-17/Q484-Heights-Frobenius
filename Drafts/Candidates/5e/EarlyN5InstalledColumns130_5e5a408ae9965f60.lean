import EarlyN5MaskFibre128
import EarlyN5InstalledFibre129
namespace Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5InstalledColumns130 {α β γ W Ξ X D F : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (t : BoxInputs Ξ X D ↥(allSelections α (β × γ))
      ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N
      (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)
    (fr₀ fr : W × (Fin k → Fin N) ≃ F)
    (l : Bool → Ξ) (mask : Bool → Finset (Fin k))
    (hl : ∀ b, t.letter (l b) = Sum.inr (mask b))
    (S : Finset (W × (Fin k → Fin N)))
    (hs : s (l false) = s (l true))
    (hd : ∀ p ∉ S, d (l false) p = d (l true) p)
    (Λ : Set ((α → γ) → ZMod N)) (label : t.Λ ≃ ↥Λ) :
    let w := installBoxLattice t A₀ res s d
    letI := w.finΛ
    letI := w.decΛ
    (Finset.univ.filter (fun y =>
      (w.R * (w.data.1 (l false) - w.data.1 (l true)) * w.C).col y ≠ 0)).card ≤
      Fintype.card (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) m J) *
      Nat.card (Subtype (allowedLabels β Λ)) * S.card := by
  intro w
  letI := w.finΛ
  letI := w.decΛ
  let a := (allowedLabelEquiv β Λ).trans (Equiv.prodComm _ _)
  let b := Equiv.arrowCongr (collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)).symm label.symm
  let lab := a.trans (Equiv.prodCongr b (Equiv.refl _))
  obtain ⟨letters,bad,hcard,agree⟩ := earlyN5InstalledFibre129 t A₀ res s d fr₀ fr l mask hl S hs hd
  have bound := Q484.Compression.BoxInputs.earlyN5MaskFibre128 w lab fr₀ fr l mask letters bad agree
  refine bound.trans ?_
  letI := t.finΛ
  rw [hcard, Nat.card_congr lab, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
  simp only [Nat.mul_assoc, Nat.le_refl]
end Q484.Corners
