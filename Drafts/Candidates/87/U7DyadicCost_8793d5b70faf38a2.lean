import Q484.PositiveSection.ZeroQEnvelope

namespace Q484.Local
open Q484.PositiveSection Q484.Smooth NumberField
open scoped NumberField

theorem u7DyadicCost : ∀ {F I U : Type} [Field F] [NumberField F]
    (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax : ℕ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2 : F) ^ bits u * (q u).coeff m =
      (a : F) + (c : F) * root)
    (B : ℝ) (hB : 0 ≤ B) (r₀ : U → ℝ) (r : ℝ) (hr₀ : ∀ u, r₀ u ≤ r)
    (ha : ∀ u (τ : F →+* ℂ) m, ‖τ ((q u).coeff m)‖ ≤
      B * Real.exp (r₀ u) + 2 / (2 : ℝ) ^ bits u),
    let H := bitsMax * Real.log 2 + Real.log (max 1 (B * Real.exp r + 2))
    let scaled := fun u (m : I →₀ ℕ) => (2 : F) ^ bitsMax * (q u).coeff m
    (∀ (v : NumberField.FinitePlace F) u m, v (scaled u m) ≤ 1) ∧
    (∀ u (τ : F →+* ℂ) m, ‖τ (scaled u m)‖ ≤
      (2 : ℝ) ^ bitsMax * max 1 (B * Real.exp r + 2)) ∧
    Q484.Local.jointEnvelope (K := F) (fun z => ∃ u m, scaled u m = z) H := by
  intro F I U _ _ q bits bitsMax root hr hb hden B hB r₀ r hr₀ ha H scaled
  have integral (u : U) (m : I →₀ ℕ) :
      ∃ b : 𝓞 F, scaled u m = algebraMap (𝓞 F) F b := by
    obtain ⟨b, he⟩ := zeroQClear hr (hb u) (hden u m)
      (↑((2 : ℕ)^bitsMax) : 𝓞 F) (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast, Nat.cast_pow, Nat.cast_ofNat] at he
    exact ⟨b,he⟩
  have arch (u : U) (τ : F →+* ℂ) (m : I →₀ ℕ) :
      ‖τ (scaled u m)‖ ≤ (2 : ℝ) ^ bitsMax * max 1 (B * Real.exp r + 2) := by
    simp only [scaled, map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (ha u τ m).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hr₀ u)) hB)
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))).trans (le_max_right _ _))
  refine ⟨?_,arch,?_⟩
  · intro v u m
    obtain ⟨b,he⟩ := integral u m
    rw [he, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F v.maximalIdeal b
  · have hmax : 1 ≤ max 1 (B * Real.exp r + 2) := le_max_left _ _
    have hpow : 1 ≤ (2 : ℝ)^bitsMax := one_le_pow₀ (by norm_num)
    have he : H = Real.log ((1 : ℕ) : ℝ) +
        Real.log (max 1 ((2 : ℝ)^bitsMax * max 1 (B * Real.exp r + 2))) := by
      rw [Nat.cast_one, Real.log_one, zero_add, max_eq_right (one_le_mul_of_one_le_of_one_le hpow hmax),
        Real.log_mul (by positivity) (ne_of_gt (zero_lt_one.trans_le hmax)), Real.log_pow]
      rfl
    rw [he]
    refine principal_joint_envelope _ 1 one_ne_zero _ ?_ ?_
    · rintro _ ⟨u,m,rfl⟩
      obtain ⟨b,heq⟩ := integral u m
      intro a _
      refine ⟨a * b, ?_⟩
      rw [map_mul, heq]
    · rintro _ ⟨u,m,rfl⟩ τ
      exact arch u τ m

end Q484.Local
