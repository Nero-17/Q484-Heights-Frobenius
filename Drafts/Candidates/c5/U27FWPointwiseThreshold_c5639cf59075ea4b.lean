import Q484.Unnumbered.AppAFWPriceN6

namespace Q484.Tensor
open Q484.Stopping Filter
open scoped Classical

theorem u27FWPointwiseThreshold : ∀ {κ ι : Type} [Fintype κ] [DecidableEq κ]
    {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, FWSideTest κ (m i) (z i) (H i))
    (growth : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, (p i).scale ≤ (m i : ℝ)^δ ∨
      ((p i).B : ℝ) ≤ (p i).scale ^ δ),
    (∀ i, 1 ≤ (p i).n + 1 ∧ (p i).n + 1 ≤ 9 ∧
      ((p i).B : ℝ)^((p i).n+1) ≤
        ((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ((p i).B : ℝ)^((p i).n+1) ≤ (m i : ℝ)^ε := by
  intro κ ι _ _ l m z H p growth
  have price (i : ι) : ((p i).B : ℝ)^((p i).n+1) ≤ (p i).scale := by
    simpa only [Real.rpow_one] using (p i).power_price (δ := 1) zero_le_one (p i).small
  constructor
  · intro i
    obtain ⟨u,_⟩ := integralForm_column_basis (p i).a (p i).lin
    have hd := Fintype.card_le_of_injective (fun j => (p i).e (u j))
      ((p i).e.injective.comp u.injective)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hd
    exact ⟨Nat.succ_pos _, hd, (price i).trans (p i).index⟩
  · intro ε he
    filter_upwards [growth (ε / 9) (by positivity)] with i hi
    rcases hi with hscale | hb
    · exact (price i).trans (hscale.trans
        (Real.rpow_le_rpow_of_exponent_le ((p i).large.le.trans (p i).scale_le_level)
          (by linarith : ε / 9 ≤ ε)))
    · exact ((p i).power_price he.le hb).trans
        (Real.rpow_le_rpow (zero_le_one.trans (p i).large.le) (p i).scale_le_level he.le)

end Q484.Tensor
