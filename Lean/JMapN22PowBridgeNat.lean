import JMapN22heightFiniteNat

namespace Q484.Crystal

theorem n22WeightPowNat {W : Type*} (L : W → ℕ → ℝ)
    (mul : ∀ w m n, 0 < m → 0 < n → L w (m*n) = L w m + L w n) :
    ∀ w (m k : ℕ), 0 < m → L w (m^k) = (k : ℝ) * L w m := by
  intro w m k hm
  induction k with
  | zero =>
    have h := mul w 1 1 (by decide) (by decide)
    rw [one_mul] at h
    have h1 : L w 1 = 0 := by linarith
    simp [h1]
  | succ k ih =>
    rw [pow_succ, mul w _ _ (pow_pos hm k) hm, ih, Nat.cast_succ, add_mul, one_mul]

theorem n22FiniteDenominatorOfMulNat {W : Type*} (L : W → ℕ → ℝ)
    (mul : ∀ w m n, 0 < m → 0 < n → L w (m*n) = L w m + L w n)
    (nn : ∀ w m, 0 < m → 0 ≤ L w m)
    (pos : ∀ w, ∃ p : ℕ, 0 < p ∧ 0 < L w p)
    (c : W → ℝ) (s : Finset W) (supp : ∀ w, w ∉ s → c w = 0)
    (C : ℝ) (I : ℕ → Type*) (x : (N : ℕ) → W → I N → Fin 3 → ℝ)
    (bound : ∀ N, 0 < N → ∀ w i j, x N w i j ≤ c w + C * L w N) :
    ∃ M k : ℕ, 0 < M ∧ ∀ N, 0 < N → ∀ w,
      (∀ i j, x N w i j ≤ L w (M*N^k)) ∧
      ∀ D : ℕ, ∀ a : Fin D → I N × Fin 3,
        (∑ r, x N w (a r).1 (a r).2) ≤ L w ((M*N^k)^D) := by
  exact n22FiniteDenominatorNat L mul (n22WeightPowNat L mul) nn pos c s supp C I x bound

end Q484.Crystal
