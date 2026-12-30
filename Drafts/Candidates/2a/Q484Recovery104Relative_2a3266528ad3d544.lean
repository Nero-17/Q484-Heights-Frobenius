import Q484.Smooth.Relative

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 3000000

theorem recovery104Relative {X : Type} [Fintype X] [DecidableEq X]
    (N s m H U : ℕ) [Nonempty (sliceData H m N s)]
    (physical rounded : sliceWords m s → Matrix X X ℂ)
    (out roundedOut : Matrix (sliceEndpoint H m N s) X ℂ)
    (input roundedIn : Matrix X (sliceEndpoint H m N s) ℂ)
    (M δ R S endpoint residual : ℝ)
    (hR : 0 ≤ R)
    (ho : ∀ a x, ‖out a x‖ ≤ R) (hi : ∀ x b, ‖input x b‖ ≤ S) :
    let stationError := 2 * ((Fintype.card X : ℝ)^(m*s) * (m*s + 1 : ℕ) * M^(m*s) * δ)
    let ideal := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (out * physical p.1 * input) p.2.1 p.2.2
    let fixed := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (out * rounded p.1 * input) p.2.1 p.2.2
    let result := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (roundedOut * rounded p.1 * roundedIn) p.2.1 p.2.2
    let reference := Real.sqrt (∑ p, ‖exactTest N s m H p‖ ^ 2)
    let cost := endpoint + (((Fintype.card X : ℝ) *
      ((Fintype.card X : ℝ) * (R * stationError) * S)) + residual)
    (∀ z x y, ‖physical z x y - rounded z x y‖ ≤ stationError) →
    (∀ p, ‖result p - fixed p‖ ≤ endpoint) →
    (∀ p, ‖ideal p - exactTest N s m H p‖ ≤ residual) →
    (Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) : ℝ) *
      cost ^ 2 ≤ ((1 / (2 : ℝ)^(U^400)) * reference) ^ 2 →
    0 < reference ∧
    Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) ≤
      (1 / (2 : ℝ)^(U^400)) * reference ∧
    Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) / reference ≤
      1 / (2 : ℝ)^(U^400) := by
  intro stationError ideal fixed result reference cost hprod hend hres hcost
  have hpos : 0 < reference := lt_of_lt_of_le zero_lt_one (exactTest_norm_ge_one N s m H)
  have left (z : sliceWords m s) (a : sliceEndpoint H m N s) (y : X) :
      ‖(out * (physical z - rounded z)) a y‖ ≤
        (Fintype.card X : ℝ) * (R * stationError) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x : X, R * stationError := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, Matrix.sub_apply]
        exact mul_le_mul (ho a x) (hprod z x y) (norm_nonneg _) hR
      _ = _ := by simp
  have middle (p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) :
      ‖fixed p - ideal p‖ ≤
        (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (R * stationError) * S) := by
    rw [norm_sub_rev]
    unfold ideal fixed
    rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _y : X, (Fintype.card X : ℝ) * (R * stationError) * S := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [norm_mul]
        exact mul_le_mul (left p.1 p.2.1 y) (hi y p.2.2) (norm_nonneg _)
          ((norm_nonneg _).trans (left p.1 p.2.1 y))
      _ = _ := by simp
  have point (p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) :
      ‖result p - exactTest N s m H p‖ ≤ cost := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ (fixed p) _).trans (add_le_add ?_ ?_)
    · simpa only [dist_eq_norm] using hend p
    · refine (dist_triangle _ (ideal p) _).trans ?_
      simpa only [dist_eq_norm] using add_le_add (middle p) (hres p)
  have total : Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) ≤
      (1 / (2 : ℝ)^(U^400)) * reference := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, le_trans ?_ hcost⟩
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun p _ => pow_le_pow_left₀ (norm_nonneg _) (point p) 2)
  exact ⟨hpos, total, (div_le_iff₀ hpos).mpr total⟩

end Q484.Compression
