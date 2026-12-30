import Mathlib
namespace Q484.PackSeven

theorem bench18_B24 {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] {d : ℕ}
    {G : Type*} [AddCommGroup G] (e : (Fin d → L) → G) (r : ℝ) (h0 : e 0 = 0)
    (hadd : ∀ x y : Fin d → L, ‖x‖ ≤ r → ‖y‖ ≤ r → e (x+y) = e x + e y)
    (l : Fin d → L) (hl : ‖l‖ ≤ r) (N j : ℕ) (hN : ¬ p ∣ N)
    (Y : G) (hY : N • Y = j • e l) :
    ‖j • ((N : L)⁻¹ • l)‖ ≤ r ∧ N • (Y - e (j • ((N : L)⁻¹ • l))) = 0 := by
  solve | rfl | assumption | simp_all | omega | ring | positivity | aesop
end Q484.PackSeven
