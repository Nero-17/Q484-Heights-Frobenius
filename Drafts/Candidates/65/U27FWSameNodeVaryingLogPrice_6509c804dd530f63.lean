import Q484.Unnumbered20.SmallLimit
import Q484.Unnumbered20.SmallUse

open Q484.Tensor Q484.Unnumbered20 Filter Asymptotics

theorem Q484.Tensor.u27FWSameNodeVaryingLogPrice : open Q484.Tensor Q484.Unnumbered20 Filter Asymptotics in
(∀ {κ : Type} [Fintype κ] [DecidableEq κ] {ι : Type*} {l : Filter ι}
    {m : ι → ℕ} {z H : ι → ℤ} (x : ∀ i, SmallNode κ (m i) (z i) (H i))
    {D : ι → ℝ}, Tendsto D l atTop →
    ((fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i : ℝ))) →
    ((fun i => Real.log ((x i).B : ℝ)) =o[l] (fun i => Real.log (D i))) →
    (∀ᶠ i in l, D i ≤ (((x i).S.map (x i).g.toAddMonoidHom ⊔ (x i).T).index : ℝ)) →
    (∀ i, (x i).n + 1 ≤ 9) ∧
    ((fun i => Real.log (((x i).B : ℝ)^((x i).n+1))) =o[l] (fun i => Real.log (m i : ℝ))) ∧
    ∀ᶠ i in l, 1 < D i ∧ 9 * Real.log ((x i).B : ℝ) ≤ Real.log (D i) ∧
      ((x i).B : ℝ)^((x i).n+1) ≤ D i ∧
      D i ≤ (((x i).S.map (x i).g.toAddMonoidHom ⊔ (x i).T).index : ℝ)) := by
  intro κ _ _ ι l m z H x D hD hm hB hd
  have he (i : ι) : (x i).n + 1 ≤ 9 := by
    obtain ⟨u, _⟩ := Q484.Stopping.integralForm_column_basis (x i).a (x i).lin
    have hc := Fintype.card_le_of_injective (fun j => (x i).e (u j))
      ((x i).e.injective.comp u.injective)
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    omega
  obtain ⟨hlog, hprice⟩ := small_limit_varying (B := fun i => (x i).B)
    (m := m) hD hB hm (fun i => (x i).n + 1) he
  refine ⟨he, hlog, ?_⟩
  filter_upwards [hprice, hd] with i hi hidx
  have hb : 1 ≤ ((x i).B : ℝ) := by exact_mod_cast (x i).pos
  have hp : 0 < ((x i).B : ℝ) := zero_lt_one.trans_le hb
  have hpow : ((x i).B : ℝ)^9 ≤ D i := by
    apply (Real.log_le_log_iff (pow_pos hp 9) (zero_lt_one.trans hi.1)).mp
    rw [Real.log_pow]
    exact_mod_cast hi.2
  exact ⟨hi.1, hi.2, (pow_le_pow_right₀ hb (he i)).trans hpow, hidx⟩
