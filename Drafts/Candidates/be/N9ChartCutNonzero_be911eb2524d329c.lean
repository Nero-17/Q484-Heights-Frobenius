import Mathlib

theorem Q484.Local.n9ChartCutNonzero : ∀ {X : Type} [TopologicalSpace X] [PreirreducibleSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hne : V.Nonempty)
    {A : Type} [Zero A] (g : A)
    (K : X → Type) [∀ x, Zero (K x)]
    (ev : ∀ x : X, x ∈ U → A → K x)
    (hzero : ∀ x (hx : x ∈ U), ev x hx 0 = 0)
    (hcut : ∀ x (hx : x ∈ U), ev x hx g = 0 ↔ x ∉ V),
    U.Nonempty → (∃ x : X, ∃ hx : x ∈ U, x ∈ V ∧ ev x hx g ≠ 0) ∧ g ≠ 0 := by
  intro X _ _ U V hU hV hne A _ g K _ ev hzero hcut hUn
  obtain ⟨x, hx, hv⟩ := nonempty_preirreducible_inter hU hV hUn hne
  have hval : ev x hx g ≠ 0 := fun he => (hcut x hx).mp he hv
  refine ⟨⟨x, hx, hv, hval⟩, ?_⟩
  intro hg
  exact hval ((congrArg (ev x hx) hg).trans (hzero x hx))
