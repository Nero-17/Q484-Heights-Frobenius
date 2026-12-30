import U27FWGridSubsequenceGrowth
import U27FWPointwiseThreshold

namespace Q484.Tensor
open Q484.Stopping Filter Asymptotics
open scoped Classical

theorem u27FWGridUniformPrice : ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ → ℕ} {H : ℕ → ℤ} (grid : ℕ → Finset ℤ)
    (passes : ℕ → ℤ → Prop)
    (growth : ∀ δ : ℝ, 0 < δ → ∀ (t : ℕ → ℕ), StrictMono t →
      ∀ (z : ℕ → ℤ), (∀ i, z i ∈ grid (t i)) → (∀ i, passes (t i) (z i)) →
      ∀ (p : ∀ i, FWSideTest κ (m (t i)) (z i) (H (t i))),
        (∀ i, (m (t i) : ℝ)^δ < (p i).scale) →
        (fun i => Real.log ((p i).B : ℝ)) =o[atTop] (fun i => Real.log (p i).scale)),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z →
      ∀ p : FWSideTest κ (m t) z (H t),
        (p.B : ℝ)^(p.n+1) ≤ (m t : ℝ)^ε := by
  intro κ _ _ m H grid passes growth ε hε
  let Test := Σ x : {x : ℕ × ℤ // x.2 ∈ grid x.1 ∧ passes x.1 x.2},
    FWSideTest κ (m x.val.1) x.val.2 (H x.val.1)
  let time : Test → ℕ := fun i => i.1.val.1
  have branches : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in Filter.comap time atTop,
      i.2.scale ≤ (m (time i) : ℝ)^δ ∨ (i.2.B : ℝ) ≤ i.2.scale ^ δ := by
    intro δ hδ
    apply Filter.eventually_comap.mpr
    filter_upwards [u27FWGridSubsequenceGrowth (κ := κ) (m := m) (H := H)
      grid passes growth δ hδ] with t ht
    intro i hi
    subst t
    exact ht i.1.val.2 i.1.property.1 i.1.property.2 i.2
  have price := (u27FWPointwiseThreshold (κ := κ) (ι := Test)
    (l := Filter.comap time atTop) (m := fun i => m (time i))
    (z := fun i => i.1.val.2) (H := fun i => H (time i))
    (fun i => i.2) branches).2 ε hε
  filter_upwards [Filter.eventually_comap.mp price] with t ht
  intro z hz hp p
  exact ht ⟨⟨(t,z),hz,hp⟩,p⟩ rfl

end Q484.Tensor
