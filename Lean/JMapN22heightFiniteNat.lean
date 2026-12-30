import Mathlib

namespace Q484.Crystal

/-- L w m is -log |m| at a finite place, for m positive. -/
theorem n22IntegerWeightNat {W : Type*} (L : W → ℕ → ℝ)
    (mul : ∀ w m n, 0 < m → 0 < n → L w (m*n) = L w m + L w n)
    (nn : ∀ w m, 0 < m → 0 ≤ L w m)
    (pos : ∀ w, ∃ p : ℕ, 0 < p ∧ 0 < L w p)
    (c : W → ℝ) (s : Finset W) :
    ∃ M : ℕ, 0 < M ∧ ∀ w ∈ s, c w ≤ L w M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert w s _ ih =>
    obtain ⟨m,hm,hs⟩ := ih
    obtain ⟨p,hp,hwp⟩ := pos w
    obtain ⟨k,hk⟩ := exists_nat_gt (c w / L w p)
    have hpow : ∀ n : ℕ, (n : ℝ) * L w p ≤ L w (p^n) := by
      intro n
      induction n with
      | zero => simpa using nn w 1 (by decide)
      | succ n hn =>
        rw [pow_succ, mul w _ _ (pow_pos hp n) hp, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add hn le_rfl
    refine ⟨m*p^k, Nat.mul_pos hm (pow_pos hp k), ?_⟩
    intro v hv
    rw [mul v _ _ hm (pow_pos hp k)]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ((div_lt_iff₀ hwp).mp hk).le.trans
        ((hpow k).trans (le_add_of_nonneg_left (nn _ _ hm)))
    · exact (hs v hv).trans (le_add_of_nonneg_right (nn _ _ (pow_pos hp k)))

/-- One integer works for every positive N.  The label type may depend
on N.  The last bound allows repetition and a mixture of all labels
and all three coordinates.  Inputs x are positive-part logarithms. -/
theorem n22FiniteDenominatorNat {W : Type*} (L : W → ℕ → ℝ)
    (mul : ∀ w m n, 0 < m → 0 < n → L w (m*n) = L w m + L w n)
    (pow : ∀ w (m k : ℕ), 0 < m → L w (m^k) = (k : ℝ) * L w m)
    (nn : ∀ w m, 0 < m → 0 ≤ L w m)
    (pos : ∀ w, ∃ p : ℕ, 0 < p ∧ 0 < L w p)
    (c : W → ℝ) (s : Finset W) (supp : ∀ w, w ∉ s → c w = 0)
    (C : ℝ) (I : ℕ → Type*) (x : (N : ℕ) → W → I N → Fin 3 → ℝ)
    (bound : ∀ N, 0 < N → ∀ w i j, x N w i j ≤ c w + C * L w N) :
    ∃ M k : ℕ, 0 < M ∧ ∀ N, 0 < N → ∀ w,
      (∀ i j, x N w i j ≤ L w (M*N^k)) ∧
      ∀ D : ℕ, ∀ a : Fin D → I N × Fin 3,
        (∑ r, x N w (a r).1 (a r).2) ≤ L w ((M*N^k)^D) := by
  classical
  obtain ⟨M,hM,hc⟩ := n22IntegerWeightNat L mul nn pos c s
  obtain ⟨k,hk⟩ := exists_nat_gt C
  refine ⟨M,k,hM,?_⟩
  intro N hN w
  have hw : c w ≤ L w M := by
    by_cases h : w ∈ s
    · exact hc w h
    · rw [supp w h]
      exact nn w M hM
  have hx : ∀ i j, x N w i j ≤ L w (M*N^k) := by
    intro i j
    rw [mul w _ _ hM (pow_pos hN k), pow w N k hN]
    exact (bound N hN w i j).trans
      (add_le_add hw (mul_le_mul_of_nonneg_right hk.le (nn w N hN)))
  refine ⟨hx,?_⟩
  intro D a
  rw [pow w _ D (Nat.mul_pos hM (pow_pos hN k))]
  calc
    _ ≤ ∑ _r : Fin D, L w (M*N^k) := Finset.sum_le_sum fun r _ => hx _ _
    _ = _ := by simp [nsmul_eq_mul]

end Q484.Crystal
