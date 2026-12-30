import Q484.Smooth.Principal
import Q484.Smooth.GlobalShiftJointField
import Q484.Tensor.Joint
import Q484.Tensor.JointBits

namespace Q484.Tensor
open Finset
noncomputable section

private theorem u5RootNorm {F L : Type*} [Field F] [NormedField L]
    (σ : F →+* L) (ζ : F) {n : ℕ} (hn : 0 < n) (hz : ζ^n = 1) :
    ‖σ ζ‖ = 1 := by
  have h : ‖σ ζ‖^n = (1 : ℝ)^n := by
    rw [← norm_pow, ← map_pow, hz, map_one, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp h

def u5FourierEntry {F A : Type*} [Field F] (ζ : F) (s : Finset A)
    (coeff : A → ℤ) (phase : A → ℕ) (bits : ℕ) : F :=
  (∑ a ∈ s, (coeff a : F) * ζ^(phase a)) / (2 : F)^bits

theorem u5FourierFinite {F L A : Type*} [Field F] [NormedField L]
    [IsUltrametricDist L] (σ : F →+* L) (ζ : F) {n : ℕ}
    (hn : 0 < n) (hz : ζ^n = 1) (s : Finset A)
    (coeff : A → ℤ) (phase : A → ℕ) (bits : ℕ) :
    ‖σ (u5FourierEntry ζ s coeff phase bits)‖ ≤ (‖σ (2 : F)‖⁻¹)^bits := by
  classical
  unfold u5FourierEntry
  rw [map_div₀, norm_div, map_pow, norm_pow, div_eq_mul_inv, ← inv_pow]
  apply mul_le_of_le_one_left (by positivity)
  rw [map_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [map_mul, norm_mul, map_pow, norm_pow, u5RootNorm σ ζ hn hz,
      one_pow, mul_one, map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one L _

theorem u5FourierReceiving {F L A : Type*} [Field F] [NormedField L]
    [CharZero L] [IsUltrametricDist L] (p : ℕ) [Fact p.Prime]
    (σ : F →+* L) (hp : ‖σ (p : F)‖ = (p : ℝ)⁻¹)
    (ζ : F) {n : ℕ} (hn : 0 < n) (hz : ζ^n = 1) (s : Finset A)
    (coeff : A → ℤ) (phase : A → ℕ) (bits : ℕ) :
    ‖σ (u5FourierEntry ζ s coeff phase bits)‖ ≤ (2 : ℝ)^(bits : ℝ) :=
  (u5FourierFinite σ ζ hn hz s coeff phase bits).trans
    (jointBits p σ hp (bits := bits) le_rfl)

theorem u5FourierJoint {F V A : Type*} [Field F] {L : V → Type*} [∀ v, NormedField (L v)]
    [∀ v, IsUltrametricDist (L v)] (σ : ∀ v, F →+* L v) (τ : F →+* ℂ)
    (ζ : F) {n : ℕ} (hn : 0 < n) (hz : ζ^n = 1)
    (s : Finset A) (coeff : A → ℤ) (phase : A → ℕ) (bits : ℕ)
    (places : Finset V) (w : V → ℝ) (hw : ∀ v ∈ places, 0 ≤ w v) :
    let z := u5FourierEntry ζ s coeff phase bits
    Real.log (max 1 ‖τ z‖) + ∑ v ∈ places, w v * Real.log (max 1 ‖σ v z‖) ≤
      Real.log (max 1 (∑ a ∈ s, ‖τ (coeff a : F)‖)) +
        ∑ v ∈ places, w v * Real.log (max 1 ((‖σ v (2 : F)‖⁻¹)^bits)) := by
  intro z
  have ha : ‖τ z‖ ≤ ∑ a ∈ s, ‖τ (coeff a : F)‖ := by
    unfold z u5FourierEntry
    rw [map_div₀, norm_div, map_pow, norm_pow, map_ofNat]
    have ht : 1 ≤ ‖(2 : ℂ)‖^bits := by
      apply one_le_pow₀
      norm_num
    refine (div_le_self (norm_nonneg _) ht).trans ?_
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro a _
    rw [map_mul, norm_mul, map_pow, norm_pow, u5RootNorm τ ζ hn hz, one_pow, mul_one]
  have h := sample_joint_log places w (fun v => (‖σ v (2 : F)‖⁻¹)^bits)
    (fun v => ‖σ v z‖) hw
    (fun v _ => u5FourierFinite (σ v) ζ hn hz s coeff phase bits)
    (le_max_left (1 : ℝ) (∑ a ∈ s, ‖τ (coeff a : F)‖))
    (le_refl (1 : ℝ)) (Y := ‖τ z‖) (by rw [mul_one]; exact ha.trans (le_max_right _ _))
  simpa only [Real.log_one, add_zero] using h

end
end Q484.Tensor

namespace Q484.Tensor
open Q484.Smooth
open scoped NumberField

theorem u5FourierClears {F A : Type*} [Field F] [NumberField F]
    (ζ : F) {n : ℕ} (hn : 0 < n) (hz : ζ^n = 1)
    (s : Finset A) (coeff : A → ℤ) (phase : A → ℕ)
    (den : ℕ) (hd : 0 < den) :
    IdealClears (Ideal.span {(den : 𝓞 F)})
      ((∑ a ∈ s, (coeff a : F) * ζ^(phase a)) / (den : F)) := by
  apply idealClears_natCast
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  let S := (integralClosure ℤ F).toSubring
  have hζ : ζ ∈ S := by
    change IsIntegral ℤ ζ
    apply IsIntegral.of_pow hn
    rw [hz]
    exact isIntegral_one
  apply S.sum_mem
  intro a _
  exact S.mul_mem (S.intCast_mem _) (S.pow_mem hζ _)

theorem u5GlobalFourierClears {F R G A : Type} [Field F] [NumberField F]
    [Fintype R] (X : Type) [DecidableEq X] {d J n : ℕ}
    (ζ : F) (hn : 0 < n) (hz : ζ^n = 1)
    (s : Finset A) (den : R → ℕ) (hd : ∀ r, 0 < den r)
    (coeff : R → (JetIndex d J × G) → (JetIndex d J × G) → A → ℤ)
    (phase : R → (JetIndex d J × G) → (JetIndex d J × G) → A → ℕ) :
    let U := fun r => Matrix.of fun i j =>
      (∑ a ∈ s, (coeff r i j a : F) * ζ^(phase r i j a)) / (den r : F)
    let D := ∏ r, Ideal.span {(den r : 𝓞 F)}
    D ≠ ⊥ ∧ normalizedLogNorm D = ∑ r, Real.log (den r : ℝ) ∧
      ∀ i j, IdealClears D (globalShiftJointField X U i j) := by
  intro U D
  have hne : ∀ r, Ideal.span {(den r : 𝓞 F)} ≠ ⊥ :=
    fun r => natCast_span_ne_bot (hd r)
  refine ⟨?_, ?_, globalShiftJointField_clears X U
    (fun r => Ideal.span {(den r : 𝓞 F)}) (fun r i j =>
      u5FourierClears ζ hn hz s (coeff r i j) (phase r i j) (den r) (hd r))⟩
  · change (∏ r, Ideal.span {(den r : 𝓞 F)}) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hne r)
  · simpa only [D, pow_one, Nat.cast_one, one_mul, normalizedLogNorm_natCast] using
      normalizedLogNorm_prod_pow (fun r => Ideal.span {(den r : 𝓞 F)})
        Finset.univ 1 (fun r _ => hne r)
end Q484.Tensor
