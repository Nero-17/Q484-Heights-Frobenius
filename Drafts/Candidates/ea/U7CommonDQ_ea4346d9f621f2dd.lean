import Q484.Local.WeightedLetterIdentity
import Q484.Arch.ShiftedJet

namespace Q484.Local

theorem u7CommonDQ : ∀ {F X Y W σ : Type} [Field F] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (idx : Y ≃ X × ↥S)
    (U : W → Matrix Y Y F) (q : W → MvPolynomial σ F)
    (coord : X → σ → (Fin d → ℕ) → F)
    (bits : W → ℕ) (bitsMax D : ℕ) (root : F)
    (hb : ∀ w, bits w ≤ bitsMax)
    (hu : ∀ w, U w = Q484.Arch.shiftedJet S idx 1
      (fun x => Q484.Local.letterCoeff (q w) (coord x)))
    (hd : ∀ w, (q w).totalDegree ≤ D)
    (hden : ∀ w m, ∃ a c : ℤ, (2 : F) ^ bits w * (q w).coeff m =
      (a : F) + (c : F) * root),
    ∃ A B : W → (σ →₀ ℕ) → ℤ,
      (∀ w m, (2 : F) ^ bitsMax * (q w).coeff m = (A w m : F) + (B w m : F) * root) ∧
      (∀ w m, m ∈ (q w).support → Finsupp.degree m ≤ D) ∧
      ∀ w (x : X) (k r : ↥S),
        (2 : F) ^ bitsMax * U w (idx.symm (x,k)) (idx.symm (x,r)) =
          if r.val ≤ k.val then
            ∑ m ∈ (q w).support, ((A w m : F) + (B w m : F) * root) *
              Q484.Local.letterProduct (coord x) m m.support.toList (k.val - r.val)
          else 0 := by
  intro F X Y W σ _ _ d S idx U q coord bits bitsMax D root hb hu hd hden
  classical
  have clear : ∀ w m, ∃ a c : ℤ, (2 : F) ^ bitsMax * (q w).coeff m =
      (a : F) + (c : F) * root := by
    intro w m
    obtain ⟨a, c, he⟩ := hden w m
    refine ⟨2 ^ (bitsMax - bits w) * a, 2 ^ (bitsMax - bits w) * c, ?_⟩
    have hp : (2 : F) ^ bitsMax = (2 : F) ^ (bitsMax - bits w) * (2 : F) ^ bits w := by
      rw [← pow_add, Nat.sub_add_cancel (hb w)]
    rw [hp, mul_assoc, he]
    push_cast
    ring
  choose A B hAB using clear
  refine ⟨A, B, hAB, fun w m hm => (MvPolynomial.le_totalDegree hm).trans (hd w), ?_⟩
  intro w x k r
  rw [hu w]
  by_cases h : r.val ≤ k.val
  · simp only [Q484.Arch.shiftedJet, Matrix.of_apply, Equiv.apply_symm_apply,
      Equiv.Perm.one_apply, true_and, h, and_self, if_true, letterCoeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_assoc, hAB w m]
  · have hn : ¬ r ≤ k := h
    simp [Q484.Arch.shiftedJet, hn]

end Q484.Local
