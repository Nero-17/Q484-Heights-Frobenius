import H141142Bridge
import N17HPInnerExpWitness
import Q484Recovery147Cond
open MvPolynomial Q484.Height Q484.Crystal
open scoped PeriodPair
namespace Q484.Native1421
noncomputable section

theorem hpShift_actual (L : PeriodPair) (t u z : ℂ) (P : MvPolynomial (Fin 3) ℂ) :
    eval (n17ActualPoint L (t+u) z) P =
      eval (n17ActualPoint L t z) (recovery147Shift u P) := by
  rw [← recovery147Shift_eval]
  have he : n17ActualPoint L (t+u) z =
      (fun i => if i = 2 then n17ActualPoint L t z i + u else n17ActualPoint L t z i) := by
    funext i
    fin_cases i <;> norm_num [n17ActualPoint] <;> ring
  rw [he]

theorem hpInner_actual (L : PeriodPair) (t z : ℂ) (hz : z ∉ L.lattice) :
    PowerSeries.coeff 0 (n17Inner L.g₂ (n17ActualPoint L t z)) = 0 ∧
    PowerSeries.coeff 1 (n17Inner L.g₂ (n17ActualPoint L t z)) = -(t - tracePeriodZeta L z) ∧
    ∀ n : ℕ, PowerSeries.coeff (n+2) (n17Inner L.g₂ (n17ActualPoint L t z)) =
      -iteratedDeriv n ℘[L] z / (Nat.factorial (n+2) : ℂ) := by
  simp only [n17Inner, PowerSeries.coeff_mk]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpInner146, map_zero]
  · rw [hpInner146, map_neg, eval_X]
    rfl
  · intro n
    rw [hpInner146, Algebra.smul_def, map_mul, map_neg, hpX_actual L t z hz]
    change eval _ (C _) * _ = _
    rw [eval_C, div_eq_mul_inv, mul_comm]

theorem hpInner_shift_actual (L : PeriodPair) (t u z : ℂ) (hz : z ∉ L.lattice) :
    ∀ n : ℕ, PowerSeries.coeff n (n17Inner L.g₂ (n17ActualPoint L (t+u) z)) =
      PowerSeries.coeff n (n17Inner L.g₂ (n17ActualPoint L t z)) -
        (if n = 1 then u else 0) := by
  obtain ⟨h0,h1,hn⟩ := hpInner_actual L t z hz
  obtain ⟨k0,k1,kn⟩ := hpInner_actual L (t+u) z hz
  intro n
  match n with
  | 0 => simp [h0,k0]
  | 1 => rw [h1,k1,if_pos rfl]; ring
  | n+2 => rw [hn,kn,if_neg (by omega),sub_zero]

end
end Q484.Native1421
