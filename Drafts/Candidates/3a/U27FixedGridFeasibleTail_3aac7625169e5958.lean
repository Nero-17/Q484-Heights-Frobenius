import U27FixedGridLeastFeasible

open Q484.Unnumbered20 Filter Asymptotics

theorem Q484.Tensor.u27FixedGridFeasibleTail
    (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop)
    (D : ℕ → ℝ) (F : ℕ → ℤ → Type*)
    (B : ∀ t z, F t z → ℕ)
    (positive : ∀ t z (x : F t z), 1 ≤ B t z x)
    (large : ∀ᶠ t in atTop, 1 < D t)
    (cheap : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z →
      ∃ x : F t z, Real.log (B t z x : ℝ) ≤ δ * Real.log (D t)) :
    ∃ tail : ℕ → ℤ → Prop,
      (∀ᶠ t in atTop, tail t = passes t) ∧
      ∃ x : ∀ i : SmallGrid grid tail, F i.val.1 i.val.2,
        (∀ i (y : F i.val.1 i.val.2), B i.val.1 i.val.2 (x i) ≤ B i.val.1 i.val.2 y) ∧
        ((fun i => Real.log (B i.val.1 i.val.2 (x i) : ℝ)) =o[smallLayers grid tail]
          (fun i => Real.log (D i.val.1))) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (cheap 1 zero_lt_one)
  let tail := fun t z => k ≤ t ∧ passes t z
  refine ⟨tail, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop k] with t ht
    funext z
    exact propext ⟨fun h => h.2, fun h => ⟨ht,h⟩⟩
  · refine u27FixedGridLeastFeasible (grid := grid) (passes := tail) D
      (fun i => F i.val.1 i.val.2) (fun i => B i.val.1 i.val.2) ?_
      (fun i => positive i.val.1 i.val.2) large ?_
    · intro i
      obtain ⟨x,_⟩ := hk i.val.1 i.property.2.1 i.val.2 i.property.1 i.property.2.2
      exact ⟨x⟩
    · intro δ hδ
      apply Filter.eventually_comap.mpr
      filter_upwards [cheap δ hδ] with t ht
      intro i hi
      change i.val.1 = t at hi
      subst t
      exact ht i.val.2 i.property.1 i.property.2.2
