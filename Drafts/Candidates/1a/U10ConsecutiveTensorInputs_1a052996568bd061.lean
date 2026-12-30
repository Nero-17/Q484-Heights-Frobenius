import Q484.CompareFull.TensorInputs
import Q484.OneEquation.IntegerSites
import Q484.CompareFull.AutoOrigin
import Q484.Stopping.ActualSampling

open Filter
open scoped Classical
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
theorem Q484.MixedSlots.u10ConsecutiveTensorInputs :
    ∀ {L Vars : Type} [Field L] [NumberField L] [Fintype Vars]
        {M D : ℕ → ℕ} (scale : Q484.Scales.PaperScale M D)
        {k d : ℕ} (e : Fin d → L) (h : Fin d → ℂ)
        (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (A : ℝ),
        ∃ (c₀ n : ℕ), 0 < c₀ ∧
        ∀ cGrid : ℝ, ∀ᶠ r in Filter.atTop,
          let m := M r
          let sz := ⌊(m : ℝ) * (D r : ℝ) ^ (2 * Q484.MovingCompare.exponent d k) *
            Q484.Scales.smoothR m ^ cGrid⌋₊ + 1
          let b := (m : ℝ) ^ n
          let A' := max A (n : ℝ)
          ∀ [NeZero (m^k)] (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) [Fintype S],
          S.index = m →
          Q484.Stopping.sampledBounds (fun x => ∏ i, h (x i)) m k (m^k) S →
          ∀ {K : Type} [Field K] [NumberField K] [Algebra L K]
            (σ₀ : K →ₐ[ℚ] ℂ) (U : Fin k → Matrix (Fin d) (Fin d) ℂ),
          let h₀ := Q484.CompareFull.autoTensor K k e
          let transformed := Q484.Smooth.globalFullTransform U (fun j => σ₀ (h₀ j))
          transformed = (fun x => ∏ i, h (x i)) →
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
          (∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b)
    := by
  intro L Vars _ _ _ M D scale k d e h tensor A
  obtain ⟨c₀, hc, inputs⟩ := Q484.CompareFull.tensorInputs
    (fun j : Fin k → Fin d => ∏ a, e (j a)) tensor
  obtain ⟨n, hn⟩ := inputs 3
  refine ⟨c₀, n, hc, ?_⟩
  intro cGrid
  filter_upwards [scale.m_top.eventually hn,
    scale.m_top.eventually (eventually_ge_atTop 1),
    Q484.OneEquation.integerSites scale d k cGrid] with r hr hm hs
  intro m sz b A' _ S _ hindex cond K _ _ _ σ₀ U h₀ transformed heq B hB hBA tens h₁
  obtain ⟨hb, hd₀, ha₀, hd₁, ha₁⟩ := hr K
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hb' : b ≤ (m : ℝ)^A' := by
    change (m : ℝ)^n ≤ (m : ℝ)^(max A (n : ℝ))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm' (le_max_right _ _)
  refine ⟨hindex, ?_, hB, hBA.trans (Real.rpow_le_rpow_of_exponent_le hm'
    (le_max_left _ _)), hb, hb', hd₀, ha₀, ?_⟩
  · rw [heq]
    exact cond
  · intro places
    exact ⟨fun _ _ i => hd₁ (fun a => ((i a).val : ℤ)),
      fun _ _ i => ha₁ (fun a => ((i a).val : ℤ)) (fun a => hs.2.2 (i a))⟩
