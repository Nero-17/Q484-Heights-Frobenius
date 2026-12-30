import Q484.Unnumbered20.SmallGrid

open Q484.Unnumbered20 Filter Asymptotics

theorem Q484.Tensor.u27FixedGridLeastFeasible
    {grid : ℕ → Finset ℤ} {passes : ℕ → ℤ → Prop}
    (D : ℕ → ℝ) (F : SmallGrid grid passes → Type*)
    (B : ∀ i, F i → ℕ) (available : ∀ i, Nonempty (F i))
    (positive : ∀ i (x : F i), 1 ≤ B i x)
    (large : ∀ᶠ t in atTop, 1 < D t)
    (cheap : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in smallLayers grid passes,
      ∃ x : F i, Real.log (B i x : ℝ) ≤ δ * Real.log (D i.val.1)) :
    ∃ x : ∀ i, F i, (∀ i (y : F i), B i (x i) ≤ B i y) ∧
      ((fun i => Real.log (B i (x i) : ℝ)) =o[smallLayers grid passes]
        (fun i => Real.log (D i.val.1))) := by
  classical
  have least : ∀ i, ∃ x : F i, ∀ y : F i, B i x ≤ B i y := by
    intro i
    have hex : ∃ n : ℕ, ∃ x : F i, B i x = n := by
      obtain ⟨x⟩ := available i
      exact ⟨_, x, rfl⟩
    obtain ⟨x,hx⟩ := Nat.find_spec hex
    exact ⟨x, fun y => hx.le.trans (Nat.find_min' hex ⟨y,rfl⟩)⟩
  choose x hx using least
  refine ⟨x,hx,isLittleO_iff.mpr ?_⟩
  intro δ hδ
  have hd : ∀ᶠ i in smallLayers grid passes, 1 < D i.val.1 := by
    apply Filter.eventually_comap.mpr
    filter_upwards [large] with t ht
    intro i hi
    exact hi.symm ▸ ht
  filter_upwards [hd, cheap δ hδ] with i hi hcheap
  obtain ⟨y,hy⟩ := hcheap
  have hp : (1 : ℝ) ≤ B i (x i) := by exact_mod_cast positive i (x i)
  have hxy : (B i (x i) : ℝ) ≤ B i y := by exact_mod_cast hx i y
  change ‖Real.log (B i (x i) : ℝ)‖ ≤ δ * ‖Real.log (D i.val.1)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp),
    abs_of_pos (Real.log_pos hi)]
  exact (Real.log_le_log (zero_lt_one.trans_le hp) hxy).trans hy
