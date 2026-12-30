import Q484.AddBounds.Finite

namespace Q484.Crystal

theorem n22ModelExceptions (K : Type) [Field K] [NumberField K]
    (M : WeierstrassCurve K) (A I J : Type) [Finite A] [Fintype J]
    (P : J → A → MvPolynomial I K) (d : J → ℝ)
    (err : NumberField.FinitePlace K → ℝ)
    (estimate : ∀ w, err w ≤ ∑ j, d j * Real.log (Q484.AddBounds.finiteEvalBound (P j) w)) :
    ∃ s : Finset (NumberField.FinitePlace K), ∀ w, w ∉ s →
      err w ≤ 0 ∧ w (M.b₂ / 12) ≤ 1 := by
  classical
  have hu : ∀ j, ∀ᶠ w : NumberField.FinitePlace K in Filter.cofinite,
      Q484.AddBounds.finiteEvalBound (P j) w = 1 :=
    fun j => Q484.AddBounds.almost_finiteEvalBound (P j)
  have ht : ∀ᶠ w : NumberField.FinitePlace K in Filter.cofinite, w (M.b₂ / 12) ≤ 1 := by
    by_cases hz : M.b₂ / 12 = 0
    · exact Filter.Eventually.of_forall (fun w => by simp [hz])
    · have h : ∀ᶠ w : NumberField.FinitePlace K in Filter.cofinite, w (M.b₂ / 12) = 1 :=
        NumberField.FinitePlace.hasFiniteMulSupport hz
      exact h.mono (fun _ e => e.le)
  have hf : {w : NumberField.FinitePlace K | ¬ (err w ≤ 0 ∧ w (M.b₂ / 12) ≤ 1)}.Finite := by
    change ∀ᶠ w : NumberField.FinitePlace K in Filter.cofinite, err w ≤ 0 ∧ w (M.b₂ / 12) ≤ 1
    filter_upwards [Filter.eventually_all.mpr hu, ht] with w hw htrans
    exact ⟨by simpa [hw] using estimate w, htrans⟩
  refine ⟨hf.toFinset, ?_⟩
  intro w hw
  by_contra hn
  exact hw (hf.mem_toFinset.mpr hn)

end Q484.Crystal
