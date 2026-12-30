import Mathlib
namespace Q484.PackSeven

theorem bench18_B24 {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] {d : ℕ}
    {G : Type*} [AddCommGroup G] (e : (Fin d → L) → G) (r : ℝ) (h0 : e 0 = 0)
    (hadd : ∀ x y : Fin d → L, ‖x‖ ≤ r → ‖y‖ ≤ r → e (x+y) = e x + e y)
    (l : Fin d → L) (hl : ‖l‖ ≤ r) (N j : ℕ) (hN : ¬ p ∣ N)
    (Y : G) (hY : N • Y = j • e l) :
    ‖j • ((N : L)⁻¹ • l)‖ ≤ r ∧ N • (Y - e (j • ((N : L)⁻¹ • l))) = 0 := by
  have hn : ∀ n : ℕ, ‖(n : L)‖ = ‖(n : ℚ_[p])‖ := by
    intro n
    simpa only [map_natCast] using (norm_algebraMap' L (n : ℚ_[p]))
  have hu : ‖(N : L)‖ = 1 := (hn N).trans (Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN))
  have hne : (N : L) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hu
    exact zero_ne_one hu
  have hb (x : Fin d → L) (hx : ‖x‖ ≤ r) (n : ℕ) : ‖n • x‖ ≤ r := by
    rw [← Nat.cast_smul_eq_nsmul L, norm_smul, hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[p] n)).trans hx
  have he (x : Fin d → L) (hx : ‖x‖ ≤ r) (n : ℕ) : e (n • x) = n • e x := by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [succ_nsmul, hadd _ _ (hb x hx n) hx, ih, succ_nsmul]
  have hi : ‖(N : L)⁻¹ • l‖ ≤ r := by rwa [norm_smul, norm_inv, hu, inv_one, one_mul]
  have hj := hb _ hi j
  refine ⟨hj, ?_⟩
  rw [smul_sub, hY, ← he _ hj N, smul_comm N j, ← Nat.cast_smul_eq_nsmul L N, smul_smul, mul_inv_cancel₀ hne, one_smul, he l hl, sub_self]
end Q484.PackSeven
