import U27_Large
import U27NoLargeImpliesNoEqual

namespace Q484.Tensor
open U26 U27Large Filter Asymptotics
open scoped Classical

theorem u27JointGridExceptional :
(∀ {p : ℕ}, p.Prime → ∀ (b : ℂ), b.im ≠ 0 → ∀ (d : ℕ),
  ∃ (m : ℕ → ℕ) (C : ℝ), 0 < C ∧ Tendsto m atTop atTop ∧
    (∀ t, (m t).Coprime p) ∧
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (grid : ℕ → Finset ℤ),
      (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
      ((fun t => ((grid t).filter (exceptional (m t))).card : ℕ → ℝ)
        =o[atTop] (fun t => (m t : ℝ))) ∧
      (∀ᶠ t in atTop, RectPass b d (m t) C ∧
        ((grid t).filter (fun z => ¬ NoLarge κ b (m t) z ∨ ¬ NoEqual κ b (m t) z)) ⊆
          (grid t).filter (exceptional (m t))) ∧
      ((fun t => ((grid t).filter (fun z => ¬ NoLarge κ b (m t) z ∨ ¬ NoEqual κ b (m t) z)).card : ℕ → ℝ)
        =o[atTop] (fun t => (m t : ℝ)))) := by
  intro p hp b hb d
  obtain ⟨m, C, hC, hm, hc, hall⟩ := separationLarge hp b hb d
  refine ⟨m, C, hC, hm, hc, ?_⟩
  intro κ _ _ D grid hg
  obtain ⟨hsmall, hpass⟩ := hall κ D grid hg
  have hsub : ∀ᶠ t in atTop, RectPass b d (m t) C ∧
      ((grid t).filter (fun z => ¬ NoLarge κ b (m t) z ∨ ¬ NoEqual κ b (m t) z)) ⊆
        (grid t).filter (exceptional (m t)) := by
    filter_upwards [hpass] with t ht
    refine ⟨ht.1, ?_⟩
    intro z hz
    obtain ⟨hzgrid, hbad⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hzgrid, ?_⟩
    by_contra hout
    have hl : NoLarge κ b (m t) z := ht.2 z hzgrid hout
    exact hbad.elim (fun hn => hn hl)
      (fun hn => hn (u27NoLargeImpliesNoEqual κ b (m t) z hl))
  refine ⟨hsmall, hsub, isLittleO_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hsub, hsmall.def hε] with t ht hbound
  refine le_trans ?_ hbound
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast Finset.card_le_card ht.2

end Q484.Tensor
