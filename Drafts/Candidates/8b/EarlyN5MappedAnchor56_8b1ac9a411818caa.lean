import Q484.Smooth.BlockFlatten

namespace Q484.Compression
open Q484.Smooth

theorem earlyN5MappedAnchor56 {Ξ W Register Shift : Type} [DecidableEq W]
    {k N : ℕ} [NeZero N]
    (globalLetter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (coupling : Bool → Bool → Ξ) (mask : Bool → Bool → Finset (Fin k))
    (htag : ∀ b a, globalLetter (coupling b a) = .inr (mask b a))
    (F : Bool → Register × Shift →
      Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ) :
    let letter := fun l => Sum.map (blockShiftLetter N W) id (globalLetter l)
    (∃ code : Bool → (Bool ⊕ (Register × Shift)) → Ξ,
      (∀ b a, code b (.inl a) = coupling b a) ∧
      (∀ b a, letter (code b (.inl a)) = .inr (mask b a)) ∧
      ∀ b a, letter (code b (.inr a)) = .inl (F b a)) ↔
    ∀ b a, ∃ l f, globalLetter l = .inl f ∧ blockShiftLetter N W f = F b a := by
  intro letter
  constructor
  · rintro ⟨code, _, _, h⟩ b a
    have he := h b a
    unfold letter at he
    cases hl : globalLetter (code b (.inr a)) with
    | inl f =>
      rw [hl] at he
      exact ⟨code b (.inr a), f, hl, Sum.inl.inj he⟩
    | inr s =>
      rw [hl] at he
      cases he
  · intro h
    choose label freq hl hf using h
    refine ⟨fun b => Sum.elim (coupling b) (label b), fun _ _ => rfl, ?_, ?_⟩
    · intro b a
      change Sum.map (blockShiftLetter N W) id (globalLetter (coupling b a)) = _
      rw [htag b a]
      rfl
    · intro b a
      change Sum.map (blockShiftLetter N W) id (globalLetter (label b a)) = _
      rw [hl b a]
      exact congrArg Sum.inl (hf b a)

end Q484.Compression
