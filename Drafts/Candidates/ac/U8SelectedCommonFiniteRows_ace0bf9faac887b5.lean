import Q484.Local.CoefficientHeight
import Q484.Local.GroupRankNormalized
namespace Q484.Local
open NumberField
open scoped NumberField Classical
set_option maxHeartbeats 1600000
theorem u8SelectedCommonFiniteRows :
∀ {F I J A R₀ R₁ D₀ D₁ W₀ W₁ : Type} [Field F] [NumberField F]
    (incidence : Finset (I → J → A)) (f : I → J → A)
    (hf : f ∉ incidence) (hinj : Function.Injective f)
    (recv₀ recv₁ : Finset (FinitePlace F))
    (good₀ : (I → J → A) → FinitePlace F → R₀ → Prop)
    (good₁ : (I → J → A) → FinitePlace F → R₁ → Prop)
    (M₀ : (I → J → A) → W₀ → R₀ → Matrix D₀ D₀ F)
    (M₁ : (I → J → A) → W₁ → R₁ → Matrix D₁ D₁ F)
    (H₀ H₁ H : ℝ) (budget : H₀ + H₁ ≤ H * Real.log 2)
    (cert₀ : ∀ p ∉ incidence, Function.Injective p →
      ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
        (∀ s, coefficientCost s weight (fun _ => 0) ≤ H₀) ∧
        ∀ v ∉ recv₀, ∀ u r, good₀ p v r → ∀ k l,
          v (M₀ p u r k l) ≤ Real.exp (weight v))
    (cert₁ : ∀ p ∉ incidence, Function.Injective p →
      ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
        (∀ s, coefficientCost s weight (fun _ => 0) ≤ H₁) ∧
        ∀ v ∉ recv₁, ∀ u r, good₁ p v r → ∀ k l,
          v (M₁ p u r k l) ≤ Real.exp (weight v)),
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ s : Finset (FinitePlace F),
        (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * b v) ≤ H) ∧
      (∀ v ∉ recv₀, ∀ u r, good₀ f v r → ∀ k l,
        max 1 (groupRankAbs v (M₀ f u r k l)) ≤ (2 : ℝ) ^ b v) ∧
      (∀ v ∉ recv₁, ∀ u r, good₁ f v r → ∀ k l,
        max 1 (groupRankAbs v (M₁ f u r k l)) ≤ (2 : ℝ) ^ b v) := by
  intro F I J A R₀ R₁ D₀ D₁ W₀ W₁ _ _ incidence f hf hinj recv₀ recv₁
    good₀ good₁ M₀ M₁ H₀ H₁ H budget cert₀ cert₁
  obtain ⟨w₀, hn₀, sum₀, reg₀⟩ := cert₀ f hf hinj
  obtain ⟨w₁, hn₁, sum₁, reg₁⟩ := cert₁ f hf hinj
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b := fun v => (w₀ v + w₁ v) / (groupRankDegree v * Real.log 2)
  have hb (v : FinitePlace F) : 0 ≤ b v :=
    div_nonneg (add_nonneg (hn₀ v) (hn₁ v)) (mul_pos (groupRankDegree_pos v) hlog).le
  have bound (v : FinitePlace F) (x : F) (hx : v x ≤ Real.exp (w₀ v + w₁ v)) :
      max 1 (groupRankAbs v x) ≤ (2 : ℝ) ^ b v := by
    have hd := groupRankDegree_pos v
    refine max_le (Real.one_le_rpow (by norm_num) (hb v)) ?_
    calc
      groupRankAbs v x ≤ Real.exp (w₀ v + w₁ v) ^ (groupRankDegree v)⁻¹ :=
        Real.rpow_le_rpow (NonnegHomClass.apply_nonneg v x) hx (inv_nonneg.mpr hd.le)
      _ = (2 : ℝ) ^ b v := by
        rw [← Real.exp_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply congrArg Real.exp
        dsimp [b]
        field_simp
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro s
    apply (mul_le_mul_iff_left₀ hlog).mp
    rw [Finset.sum_mul]
    calc
      _ = coefficientCost s w₀ (fun _ => 0) + coefficientCost s w₁ (fun _ => 0) := by
        simp only [coefficientCost, mul_zero, Finset.sum_const_zero, add_zero,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        have hd := groupRankDegree_pos v
        have hfpos : (0 : ℝ) < Module.finrank ℚ F := by
          exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos)
        dsimp [b]
        field_simp <;> ring
      _ ≤ H * Real.log 2 := (add_le_add (sum₀ s) (sum₁ s)).trans budget
  · intro v hv u r hr k l
    exact bound v _ ((reg₀ v hv u r hr k l).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hn₁ v))))
  · intro v hv u r hr k l
    exact bound v _ ((reg₁ v hv u r hr k l).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hn₀ v))))

end Q484.Local
