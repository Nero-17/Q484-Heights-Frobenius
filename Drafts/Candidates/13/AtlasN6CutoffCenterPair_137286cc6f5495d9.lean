import AtlasN6CutoffRoot
import AtlasN6CutoffHaar
import AtlasN6CutoffThreshold
open Filter Metric MeasureTheory Q484.PositiveSection Q484.ChartFull
set_option maxHeartbeats 2400000

theorem Q484.PositiveSection.atlasN6CutoffCenterPair {g : ℕ}
    (h : (Fin g → ℂ) → ℝ) (a L Lip : ℝ) (ha : 0 < a) (hL : 0 ≤ L) (hLip : 0 ≤ Lip)
    (hlip : ∀ x y, |h x - h y| ≤ L * dist x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ),
      Tendsto R atTop atTop → Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
      ∀ᶠ j in atTop, ∀ (x : Fin g → ℂ) (w : (Fin g → ℂ) → ℝ)
        (P V : (Fin g → ℂ) → ℂ) (u p v s : ℂ) (U₀ V₀ : ℝ),
        let S := closedBall x (a / (M j : ℝ))
        0 ≤ U₀ → 0 ≤ V₀ → ‖u‖ = w x → P x * u ^ M j = p →
        (P x - V x) * u ^ M j = s → s = p - v →
        (∀ y ∈ S, 0 < w y) →
        (∀ y ∈ S, |Real.log (w x) - Real.log (w y)| ≤ Lip * dist y x) →
        IntegrableOn (fun y => ‖V y‖ ^ 2) S volume →
        IntegrableOn (fun y => (‖V y‖ * w y ^ M j) ^ 2) S volume →
        IntegrableOn (fun y => ‖P y - V y‖ ^ 2) S volume →
        IntegrableOn (fun y => (‖P y - V y‖ * w y ^ M j) ^ 2) S volume →
        ((∀ y ∈ S, 2 * (R j ^ b)⁻¹ ≤ h y) →
          volume.real S * ‖V x‖ ^ 2 ≤ ∫ y in S, ‖V y‖ ^ 2) →
        volume.real S * ‖P x - V x‖ ^ 2 ≤ (∫ y in S, ‖P y - V y‖ ^ 2) →
        (∫ y in S, (‖V y‖ * w y ^ M j) ^ 2) ≤ V₀ ^ 2 →
        (∫ y in S, (‖P y - V y‖ * w y ^ M j) ^ 2) ≤ (U₀ + V₀) ^ 2 →
        (4 * (R j ^ b)⁻¹ ≤ h x → ‖v‖ ≤ C * (M j : ℝ) ^ g * V₀) ∧
        ‖s‖ ≤ C * (M j : ℝ) ^ g * (U₀ + V₀) := by
  have dim : Module.finrank ℝ (Fin g → ℂ) = 2 * g := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]
  obtain ⟨B,hB,vol⟩ := atlasN6CutoffHaar (volume : Measure (Fin g → ℂ)) g dim a ha
  refine ⟨B * Real.exp (a * Lip), by positivity, ?_⟩
  filter_upwards [atlasN6CutoffRoot volume h a L ha hL hlip g B Lip hB.le hLip,
    atlasN6CutoffRoot volume (fun _ : Fin g → ℂ => 4) a 0 ha le_rfl
      (by intro x y; simp) g B Lip hB.le hLip, atlasN6CutoffThreshold a L] with b hv hs ht
  intro R M hR hM
  filter_upwards [hv R M hR hM, hs R M hR hM, ht R M hR hM] with j bv bs budget
  intro x w P V u p v s U₀ V₀ S hU hV hu hp hs0 hval hw hl iv iw isec iws mv ms ev es
  have pos : 0 < M j := by exact_mod_cast (show 1 ≤ (M j : ℝ) from budget.2.2.2.1)
  have hvol := vol x (M j) pos
  constructor
  · intro hx
    have eq : V x * u ^ M j = v := by
      rw [sub_mul, hp, hval] at hs0
      simpa only [sub_sub_cancel] using congrArg (fun z : ℂ => p - z) hs0
    rw [← eq, norm_mul, norm_pow, hu]
    exact bv x hx w V V₀ hV hw hl iv iw hvol mv ev
  · have small : 4 * (R j ^ b)⁻¹ ≤ (4 : ℝ) := by linarith [budget.2.2.1]
    rw [← hs0, norm_mul, norm_pow, hu]
    exact bs x small w (fun y => P y - V y) (U₀ + V₀) (add_nonneg hU hV)
      hw hl isec iws hvol (fun _ => ms) es
