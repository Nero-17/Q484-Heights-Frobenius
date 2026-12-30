import Mathlib

namespace Q484.Height.GeoN30

theorem geoN36Normalization {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : Matrix (Fin 2) (Fin 2) L) (hd : P.det ≠ 0)
    (line : ∃ (b : L) (a : Fin 2 → K), b ≠ 0 ∧ ∀ i, P i 0 = b * algebraMap K L (a i)) :
    ∃ (c : L) (u : Fin 2 → K) (v : Fin 2 → L),
      c ≠ 0 ∧ (u 0 = 1 ∨ u 1 = 1) ∧ IsUnit (c • P).det ∧
      (∀ i, (c • P) i 0 = algebraMap K L (u i)) ∧
      (∀ i, (c • P) i 1 = v i) ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) L,
        (c • P)⁻¹ * Y * (c • P) = P⁻¹ * Y * P) := by
  obtain ⟨b,a,hb,col⟩ := line
  obtain ⟨r,hr⟩ : ∃ r, P r 0 ≠ 0 := by
    by_contra! hz
    exact hd (by simp [Matrix.det_fin_two, hz])
  have ha : a r ≠ 0 := by
    intro hz
    exact hr (by simp [col r, hz])
  let c := (P r 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hr
  refine ⟨c, fun i => a i / a r, fun i => (c • P) i 1, hc, ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · fin_cases r
    · exact Or.inl (div_self ha)
    · exact Or.inr (div_self ha)
  · rw [Matrix.det_smul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc) hd)
  · intro i
    change (P r 0)⁻¹ * P i 0 = algebraMap K L (a i / a r)
    rw [mul_comm, ← div_eq_mul_inv, col i, col r, mul_div_mul_left _ _ hb, map_div₀]
  · intro Y
    letI : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hd), invOf_eq_inv,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Q484.Height.GeoN30
