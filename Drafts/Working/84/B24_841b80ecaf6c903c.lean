import Mathlib
namespace Q484.PackSeven

theorem bench18_B24 {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] {d : ℕ}
    {G : Type*} [AddCommGroup G] (e : (Fin d → L) → G) (r : ℝ) (h0 : e 0 = 0)
    (hadd : ∀ x y : Fin d → L, ‖x‖ ≤ r → ‖y‖ ≤ r → e (x+y) = e x + e y)
    (l : Fin d → L) (hl : ‖l‖ ≤ r) (N j : ℕ) (hN : ¬ p ∣ N)
    (Y : G) (hY : N • Y = j • e l) :
    ‖j • ((N : L)⁻¹ • l)‖ ≤ r ∧ N • (Y - e (j • ((N : L)⁻¹ • l))) = 0 := by
  have hcast (n : ℕ) : ‖(n : L)‖ = ‖(n : ℚ_[p])‖ := by
    simpa only [map_natCast] using norm_algebraMap' L (n : ℚ_[p])
  have hnorm : ‖(N : L)‖ = 1 := by
    rw [hcast, Padic.norm_natCast_eq_one_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN
  have hn : (N : L) ≠ 0 := by
    intro hz
    simp [hz] at hnorm
  have hb (n : ℕ) (x : Fin d → L) (hx : ‖x‖ ≤ r) : ‖n • x‖ ≤ r := by
    have hle : ‖(n : L)‖ ≤ 1 := by
      rw [hcast]
      simpa using (Padic.norm_int_le_one (p := p) (n : ℤ))
    rw [← Nat.cast_smul_eq_nsmul L, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans hx
  have he (n : ℕ) (x : Fin d → L) (hx : ‖x‖ ≤ r) : e (n • x) = n • e x := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [succ_nsmul, hadd _ _ (hb n x hx) hx, ih, succ_nsmul]
  have hl' : ‖(N : L)⁻¹ • l‖ ≤ r := by
    rw [norm_smul, norm_inv, hnorm, inv_one, one_mul]
    exact hl
  refine ⟨hb j _ hl', ?_⟩
  rw [smul_sub, hY, ← he N _ (hb j _ hl'), smul_comm N j,
    ← Nat.cast_smul_eq_nsmul L N, smul_inv_smul₀ hn, he j l hl, sub_self]
end Q484.PackSeven
