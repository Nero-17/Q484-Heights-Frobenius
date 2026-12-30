import U29FixedUntruncatedError
import Q484.Tensor.PhysicalLossBudget
import Q484.Spectral.SampleTraceRound

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Polynomial
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem u29_two_losses {U : ℕ} (hu : 2 ≤ U) :
    (2:ℝ)^(-((U:ℝ)^380)) + (2:ℝ)^(-((U:ℝ)^380)) ≤ (2:ℝ)^(-((U:ℝ)^350)) := by
  have gap : U^350 + 1 ≤ U^380 :=
    (pow_lt_pow_right₀ (show 1 < U from hu) (by decide : 350 < 380))
  have castgap : (U:ℝ)^350 + 1 ≤ (U:ℝ)^380 := by exact_mod_cast gap
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show 1 + -((U:ℝ)^380) ≤ -((U:ℝ)^350) by linarith only [castgap])
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, two_mul] at h
  exact h

/-- The same polynomial and full Gaussian support enter the trace bound,
the mass sum, and the single truncation on the station streams. -/
theorem u29_fixed_final_loss {Ω : Type} [Fintype Ω] (U s d k r m : ℕ)
    (hu : 2 ≤ U) (hc : Fintype.card Ω ≤ 2^(U^2)) :
    let b : ℕ := 2^U
    let t := U^100
    let N := t*(b+s*(b+b)+b)+b
    let prec : ℝ := ((b/4 : ℕ) : ℝ)
    U^380+2*t+k+r*t+3 ≤ b/4 →
    ∀ (p : ChainEntries s d t → GaussianInt[X]) (G Zpre : StationStreams s d t → ℝ),
    let e := streamEntries s d t
    let ref := identityPower s d t ∘ e
    let supp := fun x => gaussianSupport N (p x)
    let coeffs := fun x => gaussianRealCoeff N (p x)
    let δ := (2:ℝ)^(-((U:ℝ)^380))
    let η := (2:ℝ)^(-prec+t+k+((t:ℝ)+r*t)) + (Fintype.card Ω:ℝ)*(1/2^b)*((2:ℝ)^r)^t
    let mass := fun x => (∑ i ∈ supp x, |(coeffs x i : ℝ)|)^2
    let Zfinal := fun j => dyadicTrunc (supp (e j)) (coeffs (e j)) m
    ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ →
    frob (Zpre - u29Full N (p ∘ e)) ≤ η →
    Real.sqrt ((∑ x, mass x) / ((2:ℝ)^(m+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) →
    ‖realToArray Zpre - realToArray (fun j => ∑ i ∈ supp (e j),
      (coeffs (e j) i : ℝ) * (2:ℝ)^i)‖ ≤ η ∧
    δ + η + Real.sqrt ((∑ j, mass (e j)) / ((2:ℝ)^(m+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
    frob (ref - Zfinal - G) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
    ∀ j, ∃ z : ℤ, Zfinal j = (z:ℝ) / 2^m := by
  intro b t N prec growth p G Zpre e ref supp coeffs δ η mass Zfinal ht hl tail
  have rounded : ‖realToArray Zpre - realToArray (u29Full N (p ∘ e))‖ ≤ η := by
    rw [← realToArray_sub, realToArray_norm]
    exact hl
  have hc' : Fintype.card Ω ≤ 2^t :=
    hc.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 100)))
  let massTerm := Real.sqrt ((∑ j, mass (e j)) / ((2:ℝ)^(m+1))^2)
  have hm : massTerm ≤ (2:ℝ)^(-((U^380 : ℕ):ℝ)-2) := by
    unfold massTerm
    rw [Equiv.sum_comp e mass, Nat.cast_pow]
    exact tail
  have loss : η + massTerm ≤ δ := by
    have h := physicalLoss (P := U^380) (W := r) (L := t) (k := k) (t := t)
      (b := b) (B := (2:ℝ)^r) (lossExp := (k:ℝ)) (prec := prec)
      (by positivity) le_rfl hc' le_rfl (Nat.cast_le.mpr growth)
      (growth.trans (Nat.div_le_self b 4)) hm
    rw [Nat.cast_pow] at h
    exact h
  have total : δ + η + massTerm ≤ (2:ℝ)^(-((U:ℝ)^350)) := by
    rw [add_assoc]
    exact (add_le_add le_rfl loss).trans (u29_two_losses hu)
  refine ⟨rounded,total,?_,fun j => dyadicTrunc_denominator _ _ _⟩
  exact (complex_to_dyadic_error ref G (realToArray Zpre) (supp ∘ e) (coeffs ∘ e)
    m δ η ht rounded).trans total

#print axioms u29_fixed_final_loss
end Q484.Unnumbered20
