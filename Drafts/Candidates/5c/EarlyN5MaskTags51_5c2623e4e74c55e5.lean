import Mathlib

namespace Q484.Compression

theorem earlyN5MaskTags51 {Ξ G B Register Shift : Type} {k count : ℕ}
    (globalLetter : Ξ → G ⊕ Finset (Fin k)) (boxLetter : Ξ → B ⊕ Finset (Fin k))
    (tag : Fin count → Bool → Ξ) (mask : Fin count → Bool → Finset (Fin k))
    (htag : ∀ j b, globalLetter (tag j b) = .inr (mask j b))
    (code : Bool → (Bool ⊕ (Register × Shift)) → Ξ)
    (station : Bool → Bool → Fin count)
    (sign : Bool → Bool → Bool)
    (matchTag : ∀ b a, code b (.inl a) = tag (station b a) (sign b a))
    (compatible : ∀ j a s, globalLetter (tag j a) = .inr s →
      boxLetter (tag j a) = .inr s) :
    (∀ b a, boxLetter (code b (.inl a)) = .inr (mask (station b a) (sign b a))) ∧
    (∀ b a b' a', code b (.inl a) = code b' (.inl a') →
      mask (station b a) (sign b a) = mask (station b' a') (sign b' a')) ∧
    (∀ b a s, boxLetter (code b (.inl a)) = .inr s ↔
      s = mask (station b a) (sign b a)) := by
  have h (b a : Bool) : boxLetter (code b (.inl a)) =
      .inr (mask (station b a) (sign b a)) := by
    rw [matchTag]
    exact compatible _ _ _ (htag _ _)
  refine ⟨h, ?_, ?_⟩
  · intro b a b' a' he
    exact Sum.inr.inj ((h b a).symm.trans ((congrArg boxLetter he).trans (h b' a')))
  · intro b a s
    constructor
    · intro he
      exact Sum.inr.inj (he.symm.trans (h b a))
    · intro he
      rw [he]
      exact h b a

end Q484.Compression
