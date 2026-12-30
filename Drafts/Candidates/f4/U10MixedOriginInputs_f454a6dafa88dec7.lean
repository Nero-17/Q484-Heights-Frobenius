import Q484.CompareFull.TensorInputs
import Q484.OneEquation.IntegerSites
import Q484.SignedFull.GridTransformed
import Q484.Stopping.ActualSampling

open Filter
open scoped Classical
set_option maxHeartbeats 3000000 in
theorem Q484.MixedSlots.u10MixedOriginInputs :
  ∀ {L Vars : Type} [Field L] [NumberField L] [Algebra L ℂ] [Fintype Vars]
    {M D : ℕ → ℕ} (scale : Q484.Scales.PaperScale M D)
    {k d : ℕ} (e₀ : (Fin k → Fin d) → L) (Cσ : Matrix (Fin d) (Fin d) ℂ) (τ : ℂ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (A : ℝ),
    IsUnit Cσ.det → τ ≠ 0 →
    let U := fun _ : Fin k => (τ • Cσ⁻¹).transpose
    let V := fun _ : Fin k => (τ⁻¹ • Cσ).transpose
    let h := Q484.Readout.tensorAction k (τ • Cσ⁻¹) (fun j => algebraMap L ℂ (e₀ j))
    (∀ i, V i * U i = 1) ∧
    ∃ (c₀ n : ℕ), 0 < c₀ ∧
    ∀ cGrid : ℝ, ∀ᶠ r in Filter.atTop,
      let m := M r
      let sz := ⌊(m : ℝ) * (D r : ℝ) ^ (2 * Q484.MovingCompare.exponent d k) *
        Q484.Scales.smoothR m ^ cGrid⌋₊ + 1
      let b := (m : ℝ) ^ n
      let A' := max A (n : ℝ)
      ∀ [NeZero (m^k)] (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) [Fintype S],
      S.index = m →
      Q484.Stopping.sampledBounds h m k (m^k) S →
      ∀ {K : Type} [Field K] [NumberField K] [Algebra L K]
        (σ₀ : K →ₐ[ℚ] ℂ),
      (∀ z, σ₀ (algebraMap L K z) = algebraMap L ℂ z) →
      let h₀ := fun j => algebraMap L K (e₀ j)
      let transformed := Q484.Smooth.globalFullTransform U (fun j => σ₀ (h₀ j))
      ∀ (B : ℝ), 1 ≤ B → B ≤ (m : ℝ)^A →
      let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
      let h₁ := fun (v : Ideal (NumberField.RingOfIntegers K)) (i : Vars → Fin sz) j =>
        MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)) (tens j)
      S.index = m ∧ Q484.Stopping.sampledBounds transformed m k (m^k) S ∧
      1 ≤ B ∧ B ≤ (m : ℝ)^A' ∧ 1 ≤ b ∧ b ≤ (m : ℝ)^A' ∧
      (∀ j, (c₀:K)*h₀ j ∈ (integralClosure ℤ K).toSubring) ∧
      (∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₀ j)‖ ≤ b) ∧
      ∀ places : Finset (Ideal (NumberField.RingOfIntegers K)),
      (∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring) ∧
      (∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b) := by
  intro L Vars _ _ _ _ M D scale k d e₀ Cσ τ tensor A hC hτ U V h
  refine ⟨?_, ?_⟩
  · intro i
    unfold V U
    rw [← Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ hC, smul_smul, mul_inv_cancel₀ hτ, one_smul,
      Matrix.transpose_one]
  obtain ⟨c₀,hc,all⟩ := Q484.CompareFull.tensorInputs e₀ tensor
  obtain ⟨n,hn⟩ := all 3
  refine ⟨c₀,n,hc,?_⟩
  intro cGrid
  filter_upwards [scale.m_top.eventually hn, scale.m_top.eventually (eventually_ge_atTop 1),
    Q484.OneEquation.integerSites scale d k cGrid] with r hr hm hs
  intro m sz b A' _ S _ idx cond K _ _ _ σ₀ hσ h₀ transformed B hB hBA tens h₁
  have ht : transformed = h := by
    have he : (fun j => σ₀ (h₀ j)) = (fun j => algebraMap L ℂ (e₀ j)) :=
      funext fun j => hσ (e₀ j)
    unfold transformed
    rw [he]
    rfl
  have one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hb,hd,ha,hd₁,ha₁⟩ := hr K
  refine ⟨idx, ht.symm ▸ cond, hB, hBA.trans (Real.rpow_le_rpow_of_exponent_le one
    (le_max_left _ _)), hb, ?_, hd, ha, ?_⟩
  · unfold b
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one (le_max_right _ _)
  · intro places
    constructor
    · intro v _ i j
      exact hd₁ (fun x => ((i x).val : ℤ)) j
    · intro v _ i ψ j
      exact ha₁ (fun x => ((i x).val : ℤ)) (fun x => hs.2.2 (i x)) ψ j
