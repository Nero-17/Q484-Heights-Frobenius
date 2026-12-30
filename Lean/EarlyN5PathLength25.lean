import Mathlib

namespace Q484.Unnumbered20

theorem earlyN5PathLength25 {s : ℕ} {W : Fin s → Type} {X : Type}
    (words : ∀ j, Finset (W j)) (letters : ∀ j, W j → List X)
    (correction : Fin s → X) (p : ∀ j, Option (↥(words j))) :
    (List.ofFn (fun j => (p j).elim [correction j]
      (fun w => letters j w.val))).flatten.length =
    ∑ j, (p j).elim 1 (fun w => (letters j w.val).length) := by
  have flattenLength : ∀ (n : ℕ) (f : Fin n → List X),
      (List.ofFn f).flatten.length = ∑ j, (f j).length := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih, Fin.sum_univ_succ]
  rw [flattenLength]
  apply Finset.sum_congr rfl
  intro j _
  cases p j <;> rfl

end Q484.Unnumbered20
