import Mathlib

namespace Q484.Unnumbered20

private theorem orderedChoices25 {I : Type*} [Fintype I] [DecidableEq I]
    (s : ℕ) (S : Fin s → Type) [∀ j, Fintype (S j)]
    (term : ∀ j, S j → Matrix I I ℂ) :
    (List.ofFn (fun j => ∑ k, term j k)).prod =
      ∑ p : ∀ j, S j, (List.ofFn (fun j => term j (p j))).prod := by
  classical
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, List.prod_cons,
      ih (fun j : Fin s => S j.succ) (fun j => term j.succ),
      ← (Fin.consEquiv S).sum_comp (fun p => (List.ofFn (fun j => term j (p j))).prod),
      Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro first _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tail _
    change _ = (List.ofFn (fun j => term j (Fin.cons first tail j))).prod
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]

theorem earlyN5OrderedExpand25 {I : Type*} [Fintype I] [DecidableEq I]
    {s : ℕ} {W : Fin s → Type} (words : ∀ j, Finset (W j))
    (correction : Fin s → Matrix I I ℂ)
    (wrapped : ∀ j, W j → Matrix I I ℂ) (weight : ∀ j, W j → ℂ) :
    (List.ofFn (fun j => correction j +
      ∑ k : ↥(words j), weight j k.val • wrapped j k.val)).prod =
    ∑ p : ∀ j, Option (↥(words j)),
      (List.ofFn (fun j => (p j).elim (correction j)
        (fun k => weight j k.val • wrapped j k.val))).prod := by
  classical
  simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some] using
    orderedChoices25 s (fun j => Option (↥(words j)))
      (fun j k => k.elim (correction j) (fun a => weight j a.val • wrapped j a.val))

end Q484.Unnumbered20
