import AtlasN6CutoffWeightJoin
open Filter Metric MeasureTheory

theorem Q484.PositiveSection.atlasN6CutoffRoot {X : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (h : X → ℝ) (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L)
    (hlip : ∀ x y, |h x - h y| ≤ L * dist x y)
    (g : ℕ) (K Lip : ℝ) (hK : 0 ≤ K) (hLip : 0 ≤ Lip) :
    ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop, ∀ x : X, 4 * (R j ^ b)⁻¹ ≤ h x →
        let S := closedBall x (a / (M j : ℝ))
        ∀ (w : X → ℝ) (f : X → ℂ) (V : ℝ), 0 ≤ V →
          (∀ y ∈ S, 0 < w y) →
          (∀ y ∈ S, |Real.log (w x) - Real.log (w y)| ≤ Lip * dist y x) →
          IntegrableOn (fun y => ‖f y‖ ^ 2) S μ →
          IntegrableOn (fun y => (‖f y‖ * w y ^ M j) ^ 2) S μ →
          1 ≤ μ.real S * (K * (M j : ℝ) ^ g) ^ 2 →
          ((∀ y ∈ S, 2 * (R j ^ b)⁻¹ ≤ h y) →
            μ.real S * ‖f x‖ ^ 2 ≤ ∫ y in S, ‖f y‖ ^ 2 ∂μ) →
          (∫ y in S, (‖f y‖ * w y ^ M j) ^ 2 ∂μ) ≤ V ^ 2 →
          ‖f x‖ * w x ^ M j ≤ (K * Real.exp (a * Lip)) * (M j : ℝ) ^ g * V := by
  filter_upwards [Q484.PositiveSection.atlasN6CutoffWeightJoin μ h a L ha hL hlip] with b hb
  intro R M hR hM
  filter_upwards [hb R M hR hM] with j hj
  intro x hx S w f V hV hw hl hf hwf hvol hmean hnorm
  have scalar : (∀ y ∈ S, 2 * (R j ^ b)⁻¹ ≤ h y) →
      ‖f x‖ ^ 2 ≤ (K * (M j : ℝ) ^ g) ^ 2 * ∫ y in S, ‖f y‖ ^ 2 ∂μ := by
    intro htwo
    calc
      _ = 1 * ‖f x‖ ^ 2 := (one_mul _).symm
      _ ≤ μ.real S * (K * (M j : ℝ) ^ g) ^ 2 * ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
      _ = (K * (M j : ℝ) ^ g) ^ 2 * (μ.real S * ‖f x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmean htwo) (sq_nonneg _)
  have bound := ((hj x hx).2 w f Lip ((K * (M j : ℝ) ^ g) ^ 2)
    hLip (sq_nonneg _) hw hl hf hwf scalar).2
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := bound
    _ ≤ (K * (M j : ℝ) ^ g) ^ 2 * Real.exp (a * Lip) ^ 2 * V ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring
