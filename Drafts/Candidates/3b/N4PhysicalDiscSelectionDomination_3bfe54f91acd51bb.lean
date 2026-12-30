import Q484.ReceivingFull.SelectScale

theorem Q484.ReceivingFull.n4PhysicalDiscSelectionDomination :
∀ {I : Type} (S : Finset I) (R : ℝ) (z w g n N heightGrid D : ℕ)
    (H₀ G Hpoint M logSize Hrecv : ℝ),
  100 ≤ R → 65 ≤ z → z*(g+5) ≤ w → 1 ≤ N →
  S.card = ⌈R^31⌉₊^2 →
  (S.card : ℝ) ≤ R^z → H₀ ≤ R^z → G ≤ R^z →
  (Fintype.card (Option (Fin n)) : ℝ) ≤ R^z → (heightGrid : ℝ) ≤ R^z →
  Real.log N ≤ R^z → Hpoint ≤ R^w →
  let B := H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
    ((S.card.choose (g+1)) : ℝ) * G + Real.log N
  let H := max Hpoint (B + (heightGrid:ℝ)*Real.log N - Real.log N)
  let raw := M + (H + Real.log N)*D + logSize
  H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
    ((S.card.choose (g+1)) : ℝ) * G ≤ B - Real.log N ∧
  H ≤ R^w ∧ M + (Hpoint + Real.log N)*D + logSize ≤ raw ∧
  (M + (B + (heightGrid:ℝ)*Real.log N)*D + logSize + Hrecv) / Real.log 2 ≤
    raw / Real.log 2 + Hrecv / Real.log 2 ∧
  S.card = ⌈R^31⌉₊^2 := by
  intro I S R z w g n N heightGrid D H₀ G Hpoint M logSize Hrecv hR hz hw hN hcard ht hh hg hc he hl hp B H raw
  have hr : 1 ≤ R := by linarith
  have hy : 100 ≤ R^z := hR.trans (le_self_pow₀ hr (by omega))
  have hn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hsel := (Q484.ReceivingFull.selection_terms g S.card hy ht hh hg hc
    (Nat.cast_nonneg _) he hl hn (point := 0) (by linarith)).2.1
  have hs : B + (heightGrid : ℝ) * Real.log N ≤ R^w := by
    refine hsel.trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr hw
  have hleft : Hpoint ≤ H := le_max_left _ _
  have hright : B + (heightGrid : ℝ) * Real.log N - Real.log N ≤ H := le_max_right _ _
  refine ⟨?_, max_le hp (by linarith), ?_, ?_, hcard⟩
  · dsimp only [B]
    exact le_of_eq (add_sub_cancel_right _ _).symm
  · have hmul := mul_le_mul_of_nonneg_right (show Hpoint + Real.log N ≤ H + Real.log N by linarith) (Nat.cast_nonneg D (α := ℝ))
    dsimp only [raw]
    linarith only [hmul]
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    have hmul := mul_le_mul_of_nonneg_right
      (show B + (heightGrid : ℝ)*Real.log N ≤ H + Real.log N by linarith) (Nat.cast_nonneg D (α := ℝ))
    dsimp only [raw]
    linarith only [hmul]
