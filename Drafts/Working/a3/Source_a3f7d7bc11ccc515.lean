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
  have hu : ‖(N : L)‖ = 1 := by
    rw [hcast, Padic.norm_natCast_eq_one_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN
  have hn : (N : L) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hb (x : Fin d → L) (hx : ‖x‖ ≤ r) (m : ℕ) : ‖m • x‖ ≤ r := by
    rw [← Nat.cast_smul_eq_nsmul L, norm_smul, hcast]
    have hm : ‖(m : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (m : ℤ)
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hx
  have he (x : Fin d → L) (hx : ‖x‖ ≤ r) (m : ℕ) : e (m • x) = m • e x := by
    induction m with
    | zero => simp [h0]
    | succ m ih => rw [succ_nsmul, hadd _ _ (hb x hx m) hx, ih, succ_nsmul]
  have hl' : ‖(N : L)⁻¹ • l‖ ≤ r := by rw [norm_smul, norm_inv, hu, inv_one, one_mul]; exact hl
  have hj := hb _ hl' j
  refine ⟨hj, ?_⟩
  rw [smul_sub, hY, ← he _ hj N, smul_comm N j, ← Nat.cast_smul_eq_nsmul L N, smul_inv_smul₀ hn, he _ hl j, sub_self]
end Q484.PackSeven
