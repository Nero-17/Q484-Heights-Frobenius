import Q484.Corners.BoxInstallLattice
namespace Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem earlyN5InstalledFibre129 {α β γ W Ξ X D F : Type} [Fintype α] [Fintype β] [Fintype γ]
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
    (hd : ∀ p ∉ S, d (l false) p = d (l true) p) :
    let Q := ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N
    let w := installBoxLattice t A₀ res s d
    let ρ := fr₀.trans fr.symm
    (∀ b, w.letter (l b) = Sum.inr (mask b)) ∧
    ∃ bad : Finset ((Q × W) × (Fin k → Fin N)),
      bad.card = Fintype.card Q * S.card ∧
      ∀ (v : Q × W) (i : Fin k → Fin N), (v,i) ∉ bad →
        ∀ a, w.x (l false) (mask false) (ρ (v.2,i)).2 (v.1,(ρ (v.2,i)).1) a =
          w.x (l true) (mask true) (ρ (v.2,i)).2 (v.1,(ρ (v.2,i)).1) a := by
  intro Q w ρ
  let e := (Equiv.prodCongr (Equiv.refl Q) ρ.symm).trans
    (Equiv.prodAssoc Q W (Fin k → Fin N)).symm
  refine ⟨hl, ((Finset.univ : Finset Q) ×ˢ S).map e.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_product, Finset.card_univ]
  · rintro ⟨q₀,v⟩ i h a
    have ho : ρ (v,i) ∉ S := by
      intro hv
      apply h
      refine Finset.mem_map.mpr ⟨(q₀,ρ (v,i)), Finset.mem_product.mpr ⟨Finset.mem_univ _,hv⟩, ?_⟩
      change ((q₀,(ρ.symm (ρ (v,i))).1),(ρ.symm (ρ (v,i))).2) = ((q₀,v),i)
      rw [Equiv.symm_apply_apply]
    change s (l false) * productWeight (d (l false) (ρ (v,i))) a =
      s (l true) * productWeight (d (l true) (ρ (v,i))) a
    rw [hs, hd _ ho]
end Q484.Corners
