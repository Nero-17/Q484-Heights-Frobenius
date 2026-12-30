import Q484Recovery104Relative

namespace Q484.Compression
open Q484.Smooth
set_option maxHeartbeats 3000000

theorem recovery104EndpointError {X : Type} [Fintype X] [DecidableEq X]
    (N s m H : ℕ) (rounded : sliceWords m s → Matrix X X ℂ)
    (out roundedOut : Matrix (sliceEndpoint H m N s) X ℂ)
    (input roundedIn : Matrix X (sliceEndpoint H m N s) ℂ)
    (R S B eo ei : ℝ)
    (ho : ∀ a x, ‖out a x‖ ≤ R) (hi : ∀ x b, ‖input x b‖ ≤ S)
    (hb : ∀ z x y, ‖rounded z x y‖ ≤ B)
    (hout : ∀ a x, ‖roundedOut a x - out a x‖ ≤ eo)
    (hin : ∀ x b, ‖roundedIn x b - input x b‖ ≤ ei) :
    let endpoint := (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (eo * B) * (S + ei)) +
      (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (R * B) * ei)
    ∀ p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s,
      ‖(roundedOut * rounded p.1 * roundedIn) p.2.1 p.2.2 -
        (out * rounded p.1 * input) p.2.1 p.2.2‖ ≤ endpoint := by
  intro endpoint p
  have triple (L : Matrix (sliceEndpoint H m N s) X ℂ)
      (T : Matrix X (sliceEndpoint H m N s) ℂ) (r t : ℝ)
      (hl : ∀ a x, ‖L a x‖ ≤ r) (ht : ∀ x b, ‖T x b‖ ≤ t) :
      ‖(L * rounded p.1 * T) p.2.1 p.2.2‖ ≤
        (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (r * B) * t) := by
    have first (y : X) : ‖(L * rounded p.1) p.2.1 y‖ ≤ (Fintype.card X : ℝ) * (r * B) := by
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _x : X, r * B := by
          apply Finset.sum_le_sum
          intro x _
          rw [norm_mul]
          exact mul_le_mul (hl p.2.1 x) (hb p.1 x y) (norm_nonneg _) ((norm_nonneg _).trans (hl p.2.1 x))
        _ = _ := by simp
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _y : X, (Fintype.card X : ℝ) * (r * B) * t := by
        apply Finset.sum_le_sum
        intro y _
        rw [norm_mul]
        exact mul_le_mul (first y) (ht y p.2.2) (norm_nonneg _) ((norm_nonneg _).trans (first y))
      _ = _ := by simp
  have hr (x : X) (b : sliceEndpoint H m N s) : ‖roundedIn x b‖ ≤ S + ei := by
    calc
      _ = ‖input x b + (roundedIn x b - input x b)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hi x b) (hin x b))
  have hleft := triple (roundedOut - out) roundedIn eo (S + ei)
    (fun a x => by rw [Matrix.sub_apply]; exact hout a x) hr
  have hright := triple out (roundedIn - input) R ei ho
    (fun x b => by rw [Matrix.sub_apply]; exact hin x b)
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_apply] at hleft
  rw [Matrix.mul_sub, Matrix.sub_apply] at hright
  rw [← dist_eq_norm]
  refine (dist_triangle _ ((out * rounded p.1 * roundedIn) p.2.1 p.2.2) _).trans ?_
  simpa only [dist_eq_norm, endpoint] using add_le_add hleft hright

theorem recovery104EndpointRelative {X : Type} [Fintype X] [DecidableEq X]
    (N s m H U : ℕ) [Nonempty (sliceData H m N s)]
    (physical rounded : sliceWords m s → Matrix X X ℂ)
    (out roundedOut : Matrix (sliceEndpoint H m N s) X ℂ)
    (input roundedIn : Matrix X (sliceEndpoint H m N s) ℂ)
    (M δ R S B eo ei residual : ℝ) (hR : 0 ≤ R)
    (ho : ∀ a x, ‖out a x‖ ≤ R) (hi : ∀ x b, ‖input x b‖ ≤ S)
    (hb : ∀ z x y, ‖rounded z x y‖ ≤ B)
    (hout : ∀ a x, ‖roundedOut a x - out a x‖ ≤ eo)
    (hin : ∀ x b, ‖roundedIn x b - input x b‖ ≤ ei) :
    let endpoint := (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (eo * B) * (S + ei)) +
      (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * (R * B) * ei)
    let stationError := 2 * ((Fintype.card X : ℝ)^(m*s) * (m*s + 1 : ℕ) * M^(m*s) * δ)
    let ideal := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (out * physical p.1 * input) p.2.1 p.2.2
    let result := fun p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s =>
      (roundedOut * rounded p.1 * roundedIn) p.2.1 p.2.2
    let reference := Real.sqrt (∑ p, ‖exactTest N s m H p‖ ^ 2)
    let cost := endpoint + (((Fintype.card X : ℝ) *
      ((Fintype.card X : ℝ) * (R * stationError) * S)) + residual)
    (∀ z x y, ‖physical z x y - rounded z x y‖ ≤ stationError) →
    (∀ p, ‖ideal p - exactTest N s m H p‖ ≤ residual) →
    (Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) : ℝ) *
      cost ^ 2 ≤ ((1 / (2 : ℝ)^(U^400)) * reference) ^ 2 →
    0 < reference ∧
    Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) ≤
      (1 / (2 : ℝ)^(U^400)) * reference ∧
    Real.sqrt (∑ p, ‖result p - exactTest N s m H p‖ ^ 2) / reference ≤
      1 / (2 : ℝ)^(U^400) := by
  intro endpoint stationError ideal result reference cost hprod hres hcost
  exact recovery104Relative N s m H U physical rounded out roundedOut input roundedIn
    M δ R S endpoint residual hR ho hi hprod
    (recovery104EndpointError N s m H rounded out roundedOut input roundedIn R S B eo ei
      ho hi hb hout hin) hres hcost

end Q484.Compression
