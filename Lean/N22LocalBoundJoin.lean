import JMapN22LocalBound
import JMapN22FixedError
import JMapN22LocalJoinActual

namespace Q484.Crystal

theorem n22LocalBoundJoin : ∀ (K : Type) [Field K] [NumberField K]
    (I : ℕ → Type) (coord : (N : ℕ) → NumberField.FinitePlace K → I N → Fin 3 → ℝ)
    (x X : (N : ℕ) → NumberField.FinitePlace K → I N → ℝ)
    (err c : NumberField.FinitePlace K → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (s : Finset (NumberField.FinitePlace K))
    (outside : ∀ w, w ∉ s → err w ≤ 0 ∧ c w ≤ 1)
    (disk : ∀ N, 0 < N → ∀ w : NumberField.FinitePlace K, ∀ i : I N,
      x N w i ≤ 1 ∨ ∃ u : ℝ, 0 < u ∧ w (N : K) * u ≤ u ^ 2 ∧ x N w i = (u⁻¹) ^ 2)
    (translate : ∀ N, 0 < N → ∀ w i, X N w i ≤ max (x N w i) (c w))
    (row : ∀ N, 0 < N → ∀ w : NumberField.FinitePlace K, ∀ i : I N, ∀ j : Fin 3,
      coord N w i j ≤ err w + C * (Real.log ((w (N : K))⁻¹) + Real.log (max 1 (X N w i)) / 2)),
    ∃ M k : ℕ, 0 < M ∧ ∀ N, 0 < N → ∀ w : NumberField.FinitePlace K,
      (∀ i j, coord N w i j ≤ -Real.log (w ((M*N^k : ℕ) : K))) ∧
      ∀ D : ℕ, ∀ a : Fin D → I N × Fin 3,
        (∑ r, coord N w (a r).1 (a r).2) ≤ -Real.log (w (((M*N^k)^D : ℕ) : K)) := by
  intro K _ _ I coord x X err c C hc s outside disk translate row
  obtain ⟨b, hb⟩ := n22FixedError K err c C s outside
  apply n22LocalJoinActual K Unit (fun _ => b) (2 * C) I coord
  intro N hN w i j
  have hn : 0 < w (N : K) := by
    have hne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    apply lt_of_le_of_ne (NonnegHomClass.apply_nonneg w _)
    intro hw
    have e := congrArg (fun z : K => w z) (mul_inv_cancel₀ hne)
    rw [map_mul, ← hw, zero_mul, map_one] at e
    exact zero_ne_one e
  have hu : w (N : K) ≤ 1 := by
    have h := NumberField.FinitePlace.norm_le_one K w.maximalIdeal
      (N : NumberField.RingOfIntegers K)
    rw [map_natCast, NumberField.FinitePlace.norm_embedding_eq] at h
    exact h
  have hrow := n22LongModelRow (w (N : K)) (x N w i) (X N w i) (c w)
    C (err w) (coord N w i) hn hu hc (disk N hN w i) (translate N hN w i)
    (row N hN w i) j
  simpa using hrow.trans (hb w (w (N : K)))

end Q484.Crystal
