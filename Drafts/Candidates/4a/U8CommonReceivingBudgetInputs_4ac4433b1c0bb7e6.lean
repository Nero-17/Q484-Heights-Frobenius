import Q484.Local.GroupRankNormalized
namespace Q484.Local
open NumberField
open scoped NumberField Classical
theorem u8CommonReceivingBudgetInputs : (
open NumberField Q484.Local in open scoped NumberField Classical in
∀ {F P : Type} [Field F] [NumberField F]
    (recv₀ recv₁ : Finset (FinitePlace F))
    (b : FinitePlace F → ℝ) (hb : ∀ v, 0 ≤ b v)
    (Hfinite : ℝ) (base : ∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * b v) ≤ Hfinite)
    (primes₀ primes₁ : Finset P) (cap₀ cap₁ : P → ℝ)
    (hc₀ : ∀ p ∈ primes₀, 0 ≤ cap₀ p) (hc₁ : ∀ p ∈ primes₁, 0 ≤ cap₁ p)
    (under : FinitePlace F → P) (r₀ r₁ : FinitePlace F → ℝ)
    (cov₀ : ∀ v ∈ recv₀, under v ∈ primes₀)
    (cov₁ : ∀ v ∈ recv₁, under v ∈ primes₁)
    (hr₀ : ∀ v ∈ recv₀, r₀ v ≤ cap₀ (under v))
    (hr₁ : ∀ v ∈ recv₁, r₁ v ≤ cap₁ (under v))
    (H₀ H₁ arch₀ arch₁ size₀ size₁ : ℝ),
    let b' := fun v => if v ∈ recv₀ ∩ recv₁ then (0 : ℝ) else b v
    let fee₀ := ∑ p ∈ primes₀, cap₀ p
    let fee₁ := ∑ p ∈ primes₁, cap₁ p
    let Hmax := max H₀ H₁
    let M := max (max 0 (max (Real.logb 2 size₀) (Real.logb 2 size₁)))
      (max (fee₀ + fee₁) (Hfinite + fee₀ + fee₁ + max arch₀ arch₁))
    (∀ v, 0 ≤ b' v) ∧
    (∀ v ∉ recv₀, b' v = b v) ∧ (∀ v ∉ recv₁, b' v = b v) ∧
    (∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / Module.finrank ℚ F * b' v) ≤ Hfinite) ∧
    H₀ ≤ Hmax ∧ H₁ ≤ Hmax ∧ 0 ≤ M ∧
    size₀ ≤ (2 : ℝ) ^ M ∧ size₁ ≤ (2 : ℝ) ^ M ∧
    Hfinite + fee₀ + fee₁ + arch₀ ≤ M ∧ Hfinite + fee₀ + fee₁ + arch₁ ≤ M ∧
    ∀ v ∈ recv₀ ∩ recv₁, b' v + r₀ v + r₁ v ≤ M) := by
  intro F P _ _ recv₀ recv₁ b hb Hfinite base primes₀ primes₁ cap₀ cap₁ hc₀ hc₁
    under r₀ r₁ cov₀ cov₁ hr₀ hr₁ H₀ H₁ arch₀ arch₁ size₀ size₁ b' fee₀ fee₁ Hmax M
  have hs (x : ℝ) (hx : Real.logb 2 x ≤ M) : x ≤ (2 : ℝ) ^ M := by
    by_cases hp : 0 < x
    · calc
        x = (2 : ℝ) ^ Real.logb 2 x :=
          (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hp).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    · exact (le_of_not_gt hp).trans (by positivity)
  refine ⟨?_, ?_, ?_, ?_, le_max_left _ _, le_max_right _ _, ?_, hs size₀ ?_,
    hs size₁ ?_, ?_, ?_, ?_⟩
  · intro v
    dsimp only [b']
    split
    · exact le_rfl
    · exact hb v
  · intro v hv
    exact if_neg (fun h => hv (Finset.mem_inter.mp h).1)
  · intro v hv
    exact if_neg (fun h => hv (Finset.mem_inter.mp h).2)
  · intro s
    refine le_trans (Finset.sum_le_sum ?_) (base s)
    intro v _
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (groupRankDegree_pos v).le (Nat.cast_nonneg _))
    dsimp only [b']
    split
    · exact hb v
    · exact le_rfl
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (add_le_add_right (le_max_left _ _) _))
  · exact le_max_of_le_right (le_max_of_le_right (add_le_add_right (le_max_right _ _) _))
  · intro v hv
    obtain ⟨hv₀,hv₁⟩ := Finset.mem_inter.mp hv
    have h₀ : r₀ v ≤ fee₀ := (hr₀ v hv₀).trans (Finset.single_le_sum hc₀ (cov₀ v hv₀))
    have h₁ : r₁ v ≤ fee₁ := (hr₁ v hv₁).trans (Finset.single_le_sum hc₁ (cov₁ v hv₁))
    have hz : b' v = 0 := if_pos hv
    rw [hz, zero_add]
    exact le_max_of_le_right (le_max_of_le_left (add_le_add h₀ h₁))
end Q484.Local
