import Q484.Local.ReindexedRates
import Q484.Upper.MaskRates

open Q484.Local Q484.PositiveSection Q484.Upper
open scoped Classical NumberField
set_option maxHeartbeats 2200000 in
theorem Q484.Mixed.u10CorrectedLeftRates :
  ∀ {K F X Y R W Λ : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype X] [Fintype Y]
    (p : ℕ) [Fact p.Prime] (place : Ideal (NumberField.RingOfIntegers K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (raw : Λ → Matrix Y Y F) (proj : Matrix Y Y F) (re : X ≃ Y)
    (pick : R → W → Λ) (m : ℕ) (radius a : ℝ),
    2 ≤ radius →
    let budget := (m : ℝ) * radius^a
    let cost := (m : ℝ) * radius^(a + 1)
    Q484.PositiveSection.letterRates p place budget
      (fun i : Option Λ => Option.elim i 1 raw * proj) →
    let left := fun r w => (raw (pick r w)).submatrix re re * proj.submatrix re re
    (∀ r w, left r w = (raw (pick r w) * proj).submatrix re re) ∧
    Q484.Local.jointEnvelope (K := F) (fun z => ∃ r w i j, left r w i j = z)
      (cost * Real.log 2) ∧
    (∀ r w (τ : F →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2 : ℝ)^cost) ∧
    (∀ v r w i j, ‖algebraMap F (Q484.Division.receiveField F p place v)
      (left r w i j)‖ ≤ (2 : ℝ)^cost) := by
  intro K F X Y R W Λ _ _ _ _ _ _ _ p _ place _ _ raw proj re pick m radius a
    hr budget cost rates left
  have hrpos : 0 < radius := by linarith
  have hb : 0 ≤ budget := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hrpos.le _)
  have hc : cost = budget * radius := by
    unfold cost budget
    rw [Real.rpow_add hrpos, Real.rpow_one, mul_assoc]
  have htwice : 2 * budget ≤ cost := by
    rw [hc, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hr hb
  have hpow : (2 : ℝ)^budget ≤ (2 : ℝ)^cost :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hleft (r : R) (w : W) :
      left r w = (raw (pick r w) * proj).submatrix re re := by
    simp only [left, Matrix.submatrix_mul_equiv]
  refine ⟨hleft, ?_, ?_, ?_⟩
  · have h := (Q484.Upper.maskRates p place
        (fun i : Option Λ => Option.elim i 1 raw * proj) (fun _ => True) rates hb).1
    apply h.mono
    · rintro z ⟨r,w,i,j,hz⟩
      rw [hleft] at hz
      exact ⟨some (pick r w), trivial, re i, re j, hz⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right htwice (Real.log_nonneg (by norm_num))
  · intro r w τ i j
    rw [hleft]
    exact (rates.2.1 τ (some (pick r w)) (re i) (re j)).trans hpow
  · intro v r w i j
    rw [hleft]
    exact (rates.1 v (some (pick r w)) (re i) (re j)).trans hpow
