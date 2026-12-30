import EarlyN5FirstAbsorb57

namespace Q484.Compression

theorem earlyN5ChoiceTransport70 (s n : ℕ) {M : Type} [AddCommMonoid M] :
    let p := List.ofFn (fun t : Fin s => t.rev)
    let J := Option (↥(Finset.range (2*n+1)))
    ∃ e : (Fin s → J) ≃ (Fin p.length → J),
      (∀ choice t, e choice t = choice ((p.get t).rev)) ∧
      ∀ (asc : (Fin s → J) → M) (desc : (Fin p.length → J) → M),
        (∀ choice, asc choice = desc (fun t => choice ((p.get t).rev))) →
        (∑ choice, asc choice) = ∑ choice, desc choice := by
  classical
  intro p J
  have hp : p.length = s := by simp [p]
  let pos : Fin p.length ≃ Fin s := finCongr hp
  have align (t : Fin p.length) : (p.get t).rev = pos t := by
    apply Fin.ext
    simp [p, List.get_eq_getElem, pos, finCongr]
  let e : (Fin s → J) ≃ (Fin p.length → J) :=
    { toFun := fun choice t => choice (pos t)
      invFun := fun choice i => choice (pos.symm i)
      left_inv := by intro choice; funext i; simp
      right_inv := by intro choice; funext t; simp }
  refine ⟨e, ?_, ?_⟩
  · intro choice t
    rw [align]
    rfl
  · intro asc desc same
    apply Fintype.sum_equiv e asc desc
    intro choice
    rw [same choice]
    apply congrArg desc
    funext t
    rw [align]
    rfl

end Q484.Compression
