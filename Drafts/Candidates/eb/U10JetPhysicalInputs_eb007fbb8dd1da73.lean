import U10JetConsecutiveTensorActual
import Q484.Readout.ShiftBasis

open Filter
open scoped Classical
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
theorem Q484.MixedSlots.u10JetPhysicalInputs :
    ∀ {L Vars V : Type} [Field L] [NumberField L] [Fintype Vars]
          [AddCommGroup V] [Module ℂ V] {M D : ℕ → ℕ} (scale : Q484.Scales.PaperScale M D)
          {n₀ k d : ℕ} (a : Fin d ≃ Unit ⊕ (Option (Fin n₀) × Fin n₀))
          (period : (Fin n₀ → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n₀ → ℂ)) (mark : V)
          (tensor : (Fin k → Fin d) → MvPolynomial Vars L),
        let e := Q484.Readout.jetDirection (Fin n₀) L ∘ Q484.Stopping.targetLetter a
        let h := Q484.Readout.periodVector (2 * Real.pi * Complex.I)
          (Q484.Readout.scaledPeriod period t (2 * Real.pi * Complex.I)) (t mark) ∘ Q484.Stopping.targetLetter a
        let U := fun _ : Fin k => Q484.Readout.shiftBasisMatrix a period t mark
        ∃ (c₀ n : ℕ), 0 < c₀ ∧
        ∀ cGrid : ℝ, ∀ᶠ r in Filter.atTop,
          let m := M r
          let sz := ⌊(m : ℝ) * (D r : ℝ) ^ (2 * Q484.MovingCompare.exponent d k) *
            Q484.Scales.smoothR m ^ cGrid⌋₊ + 1
          let b := (m : ℝ) ^ n
          let A' := max 1 (n : ℝ)
          ∀ [NeZero (m^k)] (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) [Fintype S],
          S.index = m →
          Q484.Stopping.sampledBounds (fun x => ∏ i, h (x i)) m k (m^k) S →
          ∀ {K : Type} [Field K] [NumberField K] [Algebra L K]
            (σ₀ : K →ₐ[ℚ] ℂ),
          let h₀ := Q484.CompareFull.autoTensor K k e
          let transformed := Q484.Smooth.globalFullTransform U (fun j => σ₀ (h₀ j))
          let B := (m : ℝ)
          let W := fun i => (U i)⁻¹
          let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
          let h₁ := fun (v : Ideal (NumberField.RingOfIntegers K)) (i : Vars → Fin sz) j =>
            MvPolynomial.eval (fun a => (((i a).val : ℤ) : K)) (tens j)
          (∀ i, W i * U i = 1) ∧
          (∀ i x y, ‖U i x y‖ ≤ B) ∧ (∀ i x y, ‖W i x y‖ ≤ B) ∧
          S.index = m ∧ Q484.Stopping.sampledBounds transformed m k (m^k) S ∧
          1 ≤ B ∧ B ≤ (m : ℝ)^A' ∧ 1 ≤ b ∧ b ≤ (m : ℝ)^A' ∧
          (∀ j, (c₀:K)*h₀ j ∈ (integralClosure ℤ K).toSubring) ∧
          (∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₀ j)‖ ≤ b) ∧
          ∀ places : Finset (Ideal (NumberField.RingOfIntegers K)),
          (∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring) ∧
          (∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b)
    := by
  intro L Vars V _ _ _ _ _ M D scale n₀ k d a period t mark tensor e h U
  obtain ⟨c₀, n, hc, hgrid⟩ :=
    Q484.MixedSlots.u10JetConsecutiveTensorActual scale a period t mark tensor 1
  obtain ⟨R, hR⟩ := (Set.finite_range
    (fun p : Fin k × Fin d × Fin d =>
      max ‖U p.1 p.2.1 p.2.2‖ ‖(U p.1)⁻¹ p.2.1 p.2.2‖)).bddAbove
  refine ⟨c₀, n, hc, ?_⟩
  intro cGrid
  filter_upwards [hgrid cGrid, scale.m_top.eventually
    (eventually_ge_atTop ⌈max 1 R⌉₊)] with r hr hm
  intro m sz b A' _ S _ hindex hsample K _ _ _ σ₀ h₀ transformed B W tens h₁
  have hbound : max 1 R ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hB : 1 ≤ (m : ℝ) := (le_max_left _ _).trans hbound
  have hmat (i : Fin k) (x y : Fin d) :
      max ‖U i x y‖ ‖W i x y‖ ≤ B :=
    (hR ⟨(i,x,y),rfl⟩).trans ((le_max_right _ _).trans hbound)
  refine ⟨fun _ => Matrix.nonsing_inv_mul _
    (Q484.Readout.shiftBasisMatrix_unit a period t mark),
    fun i x y => (le_max_left _ _).trans (hmat i x y),
    fun i x y => (le_max_right _ _).trans (hmat i x y), ?_⟩
  exact hr S hindex hsample σ₀ (m : ℝ) hB (by rw [Real.rpow_one])
