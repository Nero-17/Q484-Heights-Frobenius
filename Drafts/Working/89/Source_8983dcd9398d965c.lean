import Mathlib
namespace Q484.PackSeven

theorem bench18_B24 {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] {d : ℕ}
    {G : Type*} [AddCommGroup G] (e : (Fin d → L) → G) (r : ℝ) (h0 : e 0 = 0)
    (hadd : ∀ x y : Fin d → L, ‖x‖ ≤ r → ‖y‖ ≤ r → e (x+y) = e x + e y)
    (l : Fin d → L) (hl : ‖l‖ ≤ r) (N j : ℕ) (hN : ¬ p ∣ N)
    (Y : G) (hY : N • Y = j • e l) :
    ‖j • ((N : L)⁻¹ • l)‖ ≤ r ∧ N • (Y - e (j • ((N : L)⁻¹ • l))) = 0 := by

  have hcast (m : ℕ) : ‖(m : L)‖ = ‖(m : ℚ_[p])‖ := by
    simpa only [map_natCast] using (norm_algebraMap' L (m : ℚ_[p]))
  have hn : ‖(N : L)‖ = 1 := by
    rw [hcast, Padic.norm_natCast_eq_one_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN
  have hn0 : (N : L) ≠ 0 := by
    intro he
    simp [he] at hn
  have hmul (m : ℕ) (x : Fin d → L) (hx : ‖x‖ ≤ r) : ‖m • x‖ ≤ r := by
    rw [← Nat.cast_smul_eq_nsmul L, norm_smul, hcast]
    have hm : ‖(m : ℚ_[p])‖ ≤ 1 := by
      simpa using (Padic.norm_int_le_one (p := p) (m : ℤ))
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hx
  have he (m : ℕ) (x : Fin d → L) (hx : ‖x‖ ≤ r) : e (m • x) = m • e x := by
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [succ_nsmul, hadd _ _ (hmul m x hx) hx, ih, succ_nsmul]
  have hi : ‖(N : L)⁻¹ • l‖ ≤ r := by
    rw [norm_smul, norm_inv, hn, inv_one, one_mul]
    exact hl
  refine ⟨hmul j _ hi, ?_⟩
  rw [smul_sub, hY, he j _ hi, smul_comm N j, ← he N _ hi,
    ← Nat.cast_smul_eq_nsmul L N, smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]
end Q484.PackSeven
