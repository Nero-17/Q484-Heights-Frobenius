import Q484.TraceFull.AsymSymbols

open Filter Q484.Scales Q484.TraceFull

theorem Q484.TraceFull.n4SameCBeforeBeta :
open Filter Q484.Scales in
∀ {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) (a : ℝ) (power : ℕ),
  ∃ C : ℕ, ∀ β : ℝ, ∀ᶠ i in atTop,
    let digits : ℕ := 2 ^ auxU k (seq i)
    let B := (2 : ℝ)^(seq i ^ C)
    let trace := (2 : ℝ)^(precision a (seq i) (D i) * smoothR (seq i)^(β + 0 + 2))
    1 ≤ seq i ∧
    (∀ budget : ℝ, budget ≤ (2 : ℝ)^(seq i ^ max 2 power) →
      budget + 2 / (2 : ℝ)^digits ≤ B ∧ budget ≤ 2^digits) ∧
    trace + 2 / (2 : ℝ)^digits ≤ B ∧ trace ≤ 2^digits := by
  intro seq D paper k hk a power
  obtain ⟨C, symbols⟩ := asymSymbols paper hk a 0 0 (max 2 power)
  refine ⟨C, ?_⟩
  intro β
  filter_upwards [symbols, paper.precision_square a (β + 0 + 2),
    paper.m_top.eventually (eventually_gt_atTop 0)] with i sym hsq hm
  intro digits B trace
  obtain ⟨_, _, _, _, cap⟩ := sym
  have hm₁ : 1 ≤ seq i := hm
  have htrace : (2 : ℝ)^(precision a (seq i) (D i) * smoothR (seq i)^(β + 0 + 2)) ≤
      (2 : ℝ)^(seq i ^ max 2 power) := by
    rw [← Real.rpow_natCast (2 : ℝ) (seq i ^ max 2 power), Nat.cast_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hsq.trans (pow_le_pow_right₀ (by exact_mod_cast hm₁) (le_max_left 2 power)))
  exact ⟨hm₁, cap, cap _ htrace⟩
