import Q484.Corners.BoxReorder
import Q484.TraceNext.LiftLocal

namespace Q484.TraceNext
open scoped Classical
open Q484.Corners

theorem earlyN5ShiftAnchor55 {Ξ P W I A Register Shift : Type}
    [DecidableEq P] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {k N count : ℕ}
    (eqv : (W × (Fin k → Fin N)) ≃ (I → A))
    (reg : Ξ → I) (mat : Ξ → Matrix A A ℂ) (shift : Ξ → Prop)
    (coupling : Bool → Bool → Ξ)
    (F : Bool → Fin count → Register × Shift →
      Matrix ((P × W) × (Fin k → Fin N)) ((P × W) × (Fin k → Fin N)) ℂ) :
    let letter := fun l => if shift l then Sum.inl (boxRegister P (jointShift eqv (reg l) (mat l)))
      else Sum.inr (∅ : Finset (Fin k))
    (∃ code : Bool → (Bool ⊕ (Register × Shift)) → Ξ,
      (∀ b a, code b (.inl a) = coupling b a) ∧
      ∀ b j a, letter (code b (.inr a)) = .inl (F b j a)) ↔
    count = 0 ∨ ∃ j₀ : Fin count,
      (∀ b j a, F b j a = F b j₀ a) ∧
      ∀ b a, ∃ l, shift l ∧ boxRegister P (jointShift eqv (reg l) (mat l)) = F b j₀ a := by
  intro letter
  constructor
  · rintro ⟨code, _, h⟩
    by_cases hc : count = 0
    · exact Or.inl hc
    let j₀ : Fin count := ⟨0, Nat.pos_of_ne_zero hc⟩
    refine Or.inr ⟨j₀, ?_, ?_⟩
    · intro b j a
      exact Sum.inl.inj ((h b j a).symm.trans (h b j₀ a))
    · intro b a
      refine ⟨code b (.inr a), ?_⟩
      have he := h b j₀ a
      by_cases hs : shift (code b (.inr a))
      · exact ⟨hs, by simpa only [letter, if_pos hs, Sum.inl.injEq] using he⟩
      · simp only [letter, if_neg hs, reduceCtorEq] at he
  · rintro (hc | ⟨j₀, same, selected⟩)
    · refine ⟨fun b => Sum.elim (coupling b) (fun _ => coupling b false), fun _ _ => rfl, ?_⟩
      intro b j a
      exact False.elim ((Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) hc)
    · choose label hl using selected
      refine ⟨fun b => Sum.elim (coupling b) (label b), fun _ _ => rfl, ?_⟩
      intro b j a
      change letter (label b a) = .inl (F b j a)
      rw [same b j a]
      simp only [letter, if_pos (hl b a).1, (hl b a).2]

end Q484.TraceNext
