import Q484.CompareFull.ExpandAlphabet

namespace Q484.CompareFull
open scoped Classical
set_option maxHeartbeats 6000000

theorem earlyN5MaskDescent99 {k d m slots J : ℕ} {β I G K : Type} [Field K]
    [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
    (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (left : Fin k × β → BoundedFrequency d m → Matrix (Q484.Smooth.JetIndex d J × G) (Q484.Smooth.JetIndex d J × G) K)
    (newLeft : Fin k × β → BoundedFrequency d m → Matrix (Q484.Smooth.JetIndex d J × G) (Q484.Smooth.JetIndex d J × G) ℂ)
    (σ : K →+* ℂ)
    (right : UnitSign → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → Q484.Smooth.JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → Q484.Smooth.JetIndex d J))) K)
    (ideal : Bool → I → Finset (Fin k) → Matrix
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → Q484.Smooth.JetIndex d J)))
      (Y × ((T × (Fin k × β → G)) × (Fin k × β → Q484.Smooth.JetIndex d J))) ℂ) :
    let original := fun w => (rawLetters T Y idx pick left right w).map σ
    let base := fun a => (right a).map σ
    let modified := fun w : I × RawDigit k =>
      Sum.elim (fun v => rawLetters T Y idx pick newLeft base (w.1,.inl v))
        (fun s => original (w.1,.inr s) + ideal true w.1 s - ideal false w.1 s) w.2
    (∀ t v, modified (t,.inl v) = rawLetters T Y idx pick newLeft base (t,.inl v)) ∧
    (∀ t s, modified (t,.inr s) = original (t,.inr s) + ideal true t s - ideal false t s) ∧
    ((∃ changedRight, modified = rawLetters T Y idx pick newLeft changedRight) ↔
      ∀ t s t' s', rawSign s = rawSign s' →
        ideal true t s - ideal false t s = ideal true t' s' - ideal false t' s') := by
  intro original base modified
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  have mask (t : I) (s : Finset (Fin k)) :
      modified (t,.inr s) = base (rawSign s) + (ideal true t s - ideal false t s) := by
    rw [← add_sub_assoc]
    rfl
  constructor
  · rintro ⟨changedRight,h⟩ t s t' s' hs
    have eq : modified (t,.inr s) = modified (t',.inr s') := by
      rw [h, rawLetters_right, rawLetters_right, hs]
    rw [mask, mask, hs] at eq
    exact add_left_cancel eq
  · intro h
    have lift (a : UnitSign) : ∃ M, ∀ t s, rawSign s = a → modified (t,.inr s) = M := by
      by_cases ha : ∃ w : I × Finset (Fin k), rawSign w.2 = a
      · obtain ⟨⟨t₀,s₀⟩,h₀⟩ := ha
        change rawSign s₀ = a at h₀
        refine ⟨modified (t₀,.inr s₀), ?_⟩
        intro t s hs
        rw [mask, mask, h t s t₀ s₀ (hs.trans h₀.symm), hs, h₀]
      · exact ⟨base a, fun t s hs => (ha ⟨(t,s),hs⟩).elim⟩
    choose changedRight hright using lift
    refine ⟨changedRight, ?_⟩
    funext w
    rcases w with ⟨t,v | s⟩
    · rfl
    · exact hright (rawSign s) t s rfl

end Q484.CompareFull
