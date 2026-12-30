import Mathlib

namespace Q484.Compression

theorem earlyN5ShiftImage52 {Ξ W Register Shift : Type} {k N count : ℕ}
    (j₀ : Fin count)
    (letter : Ξ → Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ ⊕ Finset (Fin k))
    (coupling : Bool → Bool → Ξ)
    (F : Bool → Fin count → Register × Shift →
      Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ) :
    (∃ code : Bool → (Bool ⊕ (Register × Shift)) → Ξ,
      (∀ b a, code b (.inl a) = coupling b a) ∧
      ∀ b j a, letter (code b (.inr a)) = .inl (F b j a)) ↔
    ((∀ b j a, F b j a = F b j₀ a) ∧
      ∀ b a, Sum.inl (F b j₀ a) ∈ Set.range letter) := by
  constructor
  · rintro ⟨code, _, h⟩
    refine ⟨?_, fun b a => ⟨code b (.inr a), h b j₀ a⟩⟩
    intro b j a
    exact Sum.inl.inj ((h b j a).symm.trans (h b j₀ a))
  · rintro ⟨same, image⟩
    have labels : ∀ b a, ∃ l, letter l = .inl (F b j₀ a) := image
    choose label hlabel using labels
    refine ⟨fun b => Sum.elim (coupling b) (label b), fun _ _ => rfl, ?_⟩
    intro b j a
    rw [same b j a]
    exact hlabel b a

end Q484.Compression
