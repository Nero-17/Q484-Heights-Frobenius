import Q484.ReceivingFull.Ready
import Q484.ReceivingFull.DiscBudget

open Q484.ReceivingFull Q484.Local Q484.PositiveSection Q484.Smooth Q484.Readout Q484.Arch Q484.Spread Q484.Criterion
open scoped Classical Fin.CommRing
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem Q484.ReceivingFull.u10ReadySampleBudgets :
open Q484.ReceivingFull Q484.Local Q484.PositiveSection Q484.Smooth Q484.Readout Q484.Arch Q484.Spread Q484.Criterion in
open scoped Classical Fin.CommRing in
∀ (F : Type) [Field F] [NumberField F] (J : Type) [Fintype J]
    (n N l p g t height c m₀ order d₀ b₀ n₀ bitsMax : ℕ) [NeZero N]
    (H₀ G radius δ Hq Hw Hpoint size prec S : ℝ),
    Q484.ReceivingFull.Ready F J n N l p g t height c m₀ order d₀ b₀ n₀ bitsMax
      H₀ G radius δ Hq Hw Hpoint size prec S →
    ∀ {I : Type} (sample : Finset I), sample.card = t →
    let B := H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      (t.choose (g+1) : ℝ) * G + Real.log N
    let cut := discCutoff bitsMax d₀ order radius δ (2*prec)
    let Hrecv := (bitsMax:ℝ)*Real.log 2 + (d₀:ℝ)*Real.log (max 1 radius) + ((cut+order:ℕ):ℝ)*Real.log (1/δ)
    let d := cut + order + (d₀ + (cut + order)*b₀)
    let H₁ := zeroDiscHeight J n l cut order
      (zeroWordHeight (Unit ⊕ (Option (Fin n) × J)) l (cut+order) d₀ b₀ Hq Hw)
    let degree := 2*(cut+order)+cut
    let H := H₁ + Real.log (((degree+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ)
    let logSize := Real.log (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    let aMax := (H + height*Real.log N*d + logSize) / Real.log 2
    let hTotal := (H + (B + height*Real.log N)*d + logSize + Hrecv) / Real.log 2
    let M := S/1000
    let bits := Q484.ReceivingFull.discBits (ballThreshold F) t d
      (Fintype.card (Unit ⊕ (Option (Fin n) × J))) N H Hpoint
    let recvHeight := Hrecv / Real.log 2
    let Y := ((sample.card:ℝ)+1)^c
    ballThreshold F + (sample.card:ℝ) * (H + (Hpoint + Real.log N)*d + logSize) ≤
      (bits:ℝ) * Real.log 2 ∧
    (bits:ℝ) ≤ M ∧
    1 + c * (Y * (Y + 1)) ≤ (2:ℝ)^(m₀:ℝ) ∧
    ((bits:ℝ) + hTotal + Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 + (m₀:ℝ)) *
      Real.log 2 ≤ S ∧
    max ((2:ℝ)^bits) ((2:ℝ)^recvHeight * (sample.card.factorial:ℝ)^c) ≤ (2:ℝ)^M ∧
    (2:ℝ)^aMax + c * (Y * ((2:ℝ)^aMax * Y + 1)) ≤ (2:ℝ)^(2*M) := by
  intro F _ _ J _ n N l p g t height c m₀ order d₀ b₀ n₀ bitsMax _ H₀ G radius δ Hq Hw Hpoint size prec S hr I sample ht
  subst t
  intro B cut Hrecv d H₁ degree H logSize aMax hTotal M bits recvHeight Y
  unfold Ready at hr
  obtain ⟨_,_,_,hcst,hS,hbits,htotal,hfac,hm,ha,_,_,_,_,hrecv,_,_,_,_⟩ := hr
  have hb : (bits:ℝ) ≤ M := discBits_le (threshold := ballThreshold F) (t := sample.card) (d:=d) (vars:=Fintype.card (Unit ⊕ (Option (Fin n) × J))) (N:=N) (H:=H) (Hpoint:=Hpoint) hbits
  have hm0 : 0 ≤ M := (Nat.cast_nonneg bits).trans hb
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨discBits_spec (ballThreshold F) sample.card d (Fintype.card (Unit ⊕ (Option (Fin n) × J))) N H Hpoint, hb, hcst, ?_, ?_, ?_⟩
  · have ht' : hTotal ≤ M := htotal
    have hm' : (m₀:ℝ) ≤ M := hm
    have hf' : (c:ℝ)*Real.log (sample.card.factorial:ℝ) ≤ M := hfac
    have hl' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    rw [Real.log_pow, add_mul, add_mul, div_mul_cancel₀ _ hl.ne']
    have hms : 4*M ≤ S := by unfold M at hm0 ⊢; linarith
    linarith only [hms, hf', mul_le_mul_of_nonneg_right hb hl.le, mul_le_mul_of_nonneg_right ht' hl.le, mul_le_mul_of_nonneg_right hm' hl.le, mul_le_mul_of_nonneg_left hl' hm0]
  · have hs := discScale_le (bits:=bits) (t:=sample.card) (c:=c) (Hrecv:=Hrecv) (size:=0) (bound:=M) hm0 hb hrecv
    have h := (discScale_spec bits sample.card c 0 Hrecv 0 (δ:=1) le_rfl).2.2
    rw [pow_zero,mul_one] at h
    exact (le_max_right _ _).trans (h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs))
  · have h₁ : (1:ℝ) ≤ 2^M := Real.one_le_rpow (by norm_num) hm0
    have h₂ : (2:ℝ)^aMax ≤ 2^M := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
    have h₃ : 1 + (c:ℝ)*(Y*(Y+1)) ≤ (2:ℝ)^M :=
      le_trans hcst (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm)
    have hy : 0 ≤ Y := by unfold Y; positivity
    calc
      _ ≤ (2:ℝ)^M + c * (Y * ((2:ℝ)^M * Y + (2:ℝ)^M)) := by
        exact add_le_add h₂ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right h₂ hy) h₁) hy) (Nat.cast_nonneg _))
      _ = (2:ℝ)^M * (1 + (c:ℝ)*(Y*(Y+1))) := by ring
      _ ≤ (2:ℝ)^M * (2:ℝ)^M := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = (2:ℝ)^(2*M) := by rw [two_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
