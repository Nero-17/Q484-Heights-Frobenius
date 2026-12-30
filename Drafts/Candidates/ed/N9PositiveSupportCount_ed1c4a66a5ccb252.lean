import Mathlib

namespace Q484.Local

theorem n9PositiveSupportCount :
    ∀ {X Y : Type} (fwEval : X → Y) (S T : Finset X) (P : Finset Y)
    (m : Y → ℕ) (hinj : Function.Injective fwEval)
    (hsub : T ⊆ S) (hcover : ∀ x ∈ S, fwEval x ∈ P)
    (hpos : ∀ p ∈ P, 0 < m p),
    T.card ≤ S.card ∧ S.card ≤ P.card ∧ P.card ≤ ∑ p ∈ P, m p := by
  classical
  intro X Y fwEval S T P m hinj hsub hcover hpos
  refine ⟨Finset.card_le_card hsub, ?_, ?_⟩
  · exact Finset.card_le_card_of_injOn fwEval hcover hinj.injOn
  · calc
      P.card = ∑ _p ∈ P, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ P, m p := Finset.sum_le_sum fun p hp => hpos p hp

end Q484.Local
