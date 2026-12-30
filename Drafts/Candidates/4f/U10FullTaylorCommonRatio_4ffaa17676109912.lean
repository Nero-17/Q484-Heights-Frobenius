import Q484.ReceivingFull.Taylor

open Q484.ReceivingFull
set_option maxHeartbeats 2400000
theorem Q484.ReceivingFull.u10FullTaylorCommonRatio :
open Q484.ReceivingFull in
∀ {Place E Vars : Type} [Field E] {m : ℕ}
  (slot : Fin m → Vars) (Γ : Vars → E)
  (L : Place → Type) [∀ v, NontriviallyNormedField (L v)]
  (ρ : ∀ v, E →+* L v) (B δ : ℝ), 0 ≤ B → B < δ →
  (∀ v i, ‖ρ v (Γ (slot i))‖ ≤ B) →
  let θ := (1 + B / δ) / 2
  let c := Real.logb 2 (1 / θ)
  let C := 41 / c
  0 < θ ∧ θ < 1 ∧ 0 < c ∧ 0 < C ∧ 41 ≤ c * C ∧
  (∀ P : ℝ, ⌈C * P⌉₊ = taylorOrder (P / 2) θ) ∧
  ∃ (z : ∀ v, L v) (dir : ∀ v, Vars → L v),
    ∀ v, ‖z v‖ ≤ B ∧ ‖z v‖ < δ ∧ ‖z v‖ / δ ≤ (2 : ℝ)^(-c) ∧
      ‖(fun i : Fin m => dir v (slot i))‖ ≤ 1 ∧
      (∀ a, dir v a = ρ v (Γ a) / z v) ∧
      ∀ i, ρ v (Γ (slot i)) = dir v (slot i) * z v := by
  classical
  intro Place E Vars _ m slot Γ L _ ρ B δ hb hδ hΓ θ c C
  have hd : 0 < δ := hb.trans_lt hδ
  have hr : B / δ < 1 := (div_lt_one hd).mpr hδ
  have hr₀ : 0 ≤ B / δ := div_nonneg hb hd.le
  have ht : 0 < θ := by unfold θ; linarith
  have ht₁ : θ < 1 := by unfold θ; linarith
  obtain ⟨hc, hdec⟩ := taylorDecay ht ht₁
  refine ⟨ht,ht₁,hc,div_pos (by norm_num) hc,taylorScale hc,?_,?_⟩
  · intro P
    rw [taylorOrder_eq, show 2 * (P / 2) = P by ring]
  have pick (v : Place) : ∃ z : L v, ‖z‖ ≤ B ∧ ∀ i, ‖ρ v (Γ (slot i))‖ ≤ ‖z‖ := by
    by_cases h : (Finset.univ : Finset (Fin m)).Nonempty
    · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
        (fun i => ‖ρ v (Γ (slot i))‖) h
      exact ⟨ρ v (Γ (slot i)),hΓ v i,fun j => hi j (Finset.mem_univ _)⟩
    · exact ⟨0,by simpa using hb,fun i => (h ⟨i,Finset.mem_univ _⟩).elim⟩
  choose z hz hm using pick
  refine ⟨z,fun v a => ρ v (Γ a) / z v,?_⟩
  intro v
  refine ⟨hz v,(hz v).trans_lt hδ,?_,?_,fun _ => rfl,?_⟩
  · change ‖z v‖ / δ ≤ (2:ℝ)^(-Real.logb 2 (1 / θ))
    rw [hdec]
    exact (div_le_div_of_nonneg_right (hz v) hd.le).trans (by unfold θ; linarith)
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    change ‖ρ v (Γ (slot i)) / z v‖ ≤ 1
    rw [norm_div]
    by_cases h : z v = 0
    · simp [h]
    · exact (div_le_one (norm_pos_iff.mpr h)).mpr (hm v i)
  · intro i
    by_cases h : z v = 0
    · have he : ρ v (Γ (slot i)) = 0 := norm_le_zero_iff.mp (by simpa [h] using hm v i)
      simp [he]
    · exact (div_mul_cancel₀ _ h).symm
