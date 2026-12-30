import Q484.MovingCompare.Spaces
import Q484.Unnumbered20.SmallBound

open Q484.MovingCompare Q484.Stopping
open scoped Classical

theorem Q484.Tensor.u27FWActualLeastBasisPrice : (open Q484.MovingCompare Q484.Stopping in open scoped Classical in
(∀ {n : ℕ} (W : Submodule ℚ (Fin 3 × Fin 3 → ℚ))
    (v : Module.Basis (Fin (n+1)) ℤ (lattice W)),
  let B : ℕ := Finset.univ.sup (fun i => Finset.univ.sup (fun j => ((v i).val j).natAbs))
  ∀ {N : ℕ} [NeZero N] (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N)) (D : ℝ),
    let d := (S.map g.toAddMonoidHom ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index
    1 < D → D ≤ (d : ℝ) → 9 * Real.log (B : ℝ) ≤ Real.log D →
    (B : ℝ)^(n+1) ≤ D ∧ D ≤ (d : ℝ) ∧ 1 < d ∧ B^(n+1) ≤ d)) := by
  intro n W v B N _ S g D d hD hd hlog
  have he : n + 1 ≤ 9 := by
    have h := Submodule.finrank_le (lattice W)
    rw [Module.finrank_eq_card_basis v, Fintype.card_fin, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h
  have hprice : (B : ℝ)^(n+1) ≤ D := by
    by_cases hz : B = 0
    · rw [hz, Nat.cast_zero, zero_pow (Nat.succ_ne_zero n)]
      exact zero_le_one.trans hD.le
    have hb : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hp := zero_lt_one.trans_le hb
    have hpow : (B : ℝ)^9 ≤ D := by
      apply (Real.log_le_log_iff (pow_pos hp 9) (zero_lt_one.trans hD)).mp
      rw [Real.log_pow]
      exact_mod_cast hlog
    exact (pow_le_pow_right₀ hb he).trans hpow
  exact ⟨hprice, hd, by exact_mod_cast hD.trans_le hd, by exact_mod_cast hprice.trans hd⟩
