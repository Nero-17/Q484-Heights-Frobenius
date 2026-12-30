import Q484Recovery139
import Q484Recovery141Cond
import Q484Recovery142Cond
open MvPolynomial Filter Topology Q484.Crystal Q484.Height
open scoped PeriodPair
namespace Q484.Native1421
noncomputable section

theorem hpZ_actual (g : ℂ) : hpZ g = n17ZField g := rfl

theorem hpZ_eval_iter (L : PeriodPair) (t : ℂ) (P : MvPolynomial (Fin 3) ℂ)
    (n : ℕ) (z : ℂ) (hz : z ∉ L.lattice) :
    eval (n17ActualPoint L t z) ((hpZ L.g₂)^[n] P) =
      iteratedDeriv n (fun w => eval (n17ActualPoint L t w) P) z := by
  induction n generalizing z with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    have he : (fun w => eval (n17ActualPoint L t w) ((hpZ L.g₂)^[n] P)) =ᶠ[𝓝 z]
        iteratedDeriv n (fun w => eval (n17ActualPoint L t w) P) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact ih w hw
    exact ((n17ActualChain L t z hz ((hpZ L.g₂)^[n] P)).congr_of_eventuallyEq he.symm).deriv.symm

theorem hpX_actual (L : PeriodPair) (t z : ℂ) (hz : z ∉ L.lattice) (n : ℕ) :
    eval (n17ActualPoint L t z) (hpXDeriv L.g₂ n) = iteratedDeriv n ℘[L] z := by
  rw [hpXDeriv_iter, hpZ_eval_iter L t _ n z hz]
  simp only [eval_X]
  rfl

theorem hpT_actual (L : PeriodPair) (t z : ℂ) (P : MvPolynomial (Fin 3) ℂ) :
    HasDerivAt (fun u => eval (n17ActualPoint L u z) P)
      (eval (n17ActualPoint L t z) (pderiv 2 P)) t := by
  obtain ⟨hx,hy,hb,_⟩ := recovery141Cond L.g₂
  have gen (i : Fin 3) : HasDerivAt (fun u => eval (n17ActualPoint L u z) (X i))
      (eval (n17ActualPoint L t z) (pderiv 2 (X i))) t := by
    simp only [eval_X]
    fin_cases i
    · rw [hx, map_zero]
      exact hasDerivAt_const t (℘[L] z)
    · rw [hy, map_zero]
      exact hasDerivAt_const t (℘'[L] z)
    · rw [hb, map_one]
      exact (hasDerivAt_id' t).sub_const (tracePeriodZeta L z)
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, eval_C, map_zero]
    exact hasDerivAt_const t a
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P i hp =>
    simp only [pderiv_mul, map_add, map_mul]
    convert hp.mul (gen i) using 1 <;> ring

theorem hpX_actual_t_independent (L : PeriodPair) (t u z : ℂ) (hz : z ∉ L.lattice) (n : ℕ) :
    eval (n17ActualPoint L t z) (hpXDeriv L.g₂ n) =
      eval (n17ActualPoint L u z) (hpXDeriv L.g₂ n) := by
  rw [hpX_actual L t z hz, hpX_actual L u z hz]

theorem hpZ_curve_actual (L : PeriodPair) (t z : ℂ) (hz : z ∉ L.lattice) :
    let F : MvPolynomial (Fin 3) ℂ := X 1 ^ 2 - 4 * X 0 ^ 3 + C L.g₂ * X 0 + C L.g₃
    eval (n17ActualPoint L t z) F = 0 ∧
    ∀ P Q : MvPolynomial (Fin 3) ℂ, P - Q ∈ Ideal.span {F} → ∀ n : ℕ,
      iteratedDeriv n (fun w => eval (n17ActualPoint L t w) P) z =
        iteratedDeriv n (fun w => eval (n17ActualPoint L t w) Q) z := by
  intro F
  have hf : eval (n17ActualPoint L t z) F = 0 := by
    simp only [F, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_C, eval_X]
    change ℘'[L] z ^ 2 - 4 * ℘[L] z ^ 3 + L.g₂ * ℘[L] z + L.g₃ = 0
    rw [L.derivWeierstrassP_sq z hz]
    ring
  refine ⟨hf, ?_⟩
  intro P Q h n
  rw [← hpZ_eval_iter L t P n z hz, ← hpZ_eval_iter L t Q n z hz]
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp ((hpZ_curve_descent L.g₂ L.g₃).2 n P Q h)
  apply sub_eq_zero.mp
  rw [← map_sub, hr, map_mul, hf, zero_mul]

end
end Q484.Native1421
