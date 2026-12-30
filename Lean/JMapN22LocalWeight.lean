import Mathlib

namespace Q484.Crystal

theorem n22LocalWeight (K : Type) [Field K] [NumberField K] :
    (∀ (w : NumberField.FinitePlace K) (m n : ℕ), 0 < m → 0 < n →
      -Real.log (w ((m*n : ℕ) : K)) = -Real.log (w (m : K)) + -Real.log (w (n : K))) ∧
    (∀ (w : NumberField.FinitePlace K) (m : ℕ), 0 < m → 0 ≤ -Real.log (w (m : K))) ∧
    (∀ w : NumberField.FinitePlace K, ∃ p : ℕ, 0 < p ∧ 0 < -Real.log (w (p : K))) := by
  have nz (w : NumberField.FinitePlace K) (m : ℕ) (hm : 0 < m) : w (m : K) ≠ 0 := by
    have h : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    intro he
    have e := congrArg (fun x : K => w x) (mul_inv_cancel₀ h)
    simp only [map_mul, he, zero_mul, map_one] at e
    exact zero_ne_one e
  refine ⟨?_, ?_, ?_⟩
  · intro w m n hm hn
    rw [Nat.cast_mul, map_mul, Real.log_mul (nz w m hm) (nz w n hn)]
    ring
  · intro w m _
    have h := NumberField.FinitePlace.norm_le_one K w.maximalIdeal
      (m : NumberField.RingOfIntegers K)
    rw [map_natCast, NumberField.FinitePlace.norm_embedding_eq] at h
    exact neg_nonneg.mpr (Real.log_nonpos (NonnegHomClass.apply_nonneg w _) h)
  · intro w
    let p := Ideal.absNorm w.maximalIdeal.asIdeal
    have hp : 0 < p := Nat.pos_of_ne_zero
      (fun he => w.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp he))
    have h := (NumberField.FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal
      (p : NumberField.RingOfIntegers K)).mpr (Ideal.absNorm_mem w.maximalIdeal.asIdeal)
    rw [map_natCast, NumberField.FinitePlace.norm_embedding_eq] at h
    exact ⟨p, hp, neg_pos.mpr (Real.log_neg
      (lt_of_le_of_ne (NonnegHomClass.apply_nonneg w _) (nz w p hp).symm) h)⟩

end Q484.Crystal
