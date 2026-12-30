import Mathlib

namespace Q484.TraceFull

theorem n4UniformLocalSampleIndex : ∀ {V A : Type} [Fintype V] [Nonempty V] (K : V → Type) [∀ v, Field (K v)]
    (n : V → ℕ) (bound : ℝ) (hbound : ∀ v, (n v : ℝ) ≤ bound) (hone : 1 ≤ bound)
    (sample : ∀ v, Fin (n v) → A) (coeff : ∀ v, Fin (n v) → K v)
    (admissible : A → Prop) (valid : ∀ v i, admissible (sample v i))
    (fallback : A) (hfallback : admissible fallback),
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ bound ∧
      ∃ (padded : V → Fin m → A) (weights : ∀ v, Fin m → K v),
        (∀ v j, admissible (padded v j)) ∧
        (∀ v i, ∃ j, padded v j = sample v i ∧ weights v j = coeff v i) ∧
        (∀ v j, (∃ i, padded v j = sample v i ∧ weights v j = coeff v i) ∨
          (padded v j = fallback ∧ weights v j = 0)) ∧
        ∀ (v : V) (eval : A → K v),
          (∑ j, weights v j * eval (padded v j)) =
          ∑ i, coeff v i * eval (sample v i) := by
  classical
  intro V A _ _ K _ n bound hbound hone sample coeff admissible valid fallback hfallback
  let m := max 1 (Finset.univ.sup n)
  have hn (v : V) : n v ≤ m :=
    le_trans (Finset.le_sup (f := n) (Finset.mem_univ v)) (le_max_right _ _)
  have hm : (m : ℝ) ≤ bound := by
    obtain ⟨v, _, hv⟩ := Finset.sup_mem_of_nonempty (s := Finset.univ)
      (f := n) Finset.univ_nonempty
    unfold m
    rw [← hv, Nat.cast_max, Nat.cast_one]
    exact max_le hone (hbound v)
  let padded : V → Fin m → A := fun v j =>
    if h : j.val < n v then sample v ⟨j.val,h⟩ else fallback
  let weights : ∀ v, Fin m → K v := fun v j =>
    if h : j.val < n v then coeff v ⟨j.val,h⟩ else 0
  refine ⟨m, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), hm, padded, weights, ?_, ?_, ?_, ?_⟩
  · intro v j
    unfold padded
    split
    · exact valid v _
    · exact hfallback
  · intro v i
    exact ⟨⟨i.val,lt_of_lt_of_le i.isLt (hn v)⟩, by simp [padded, i.isLt], by simp [weights, i.isLt]⟩
  · intro v j
    by_cases h : j.val < n v
    · exact Or.inl ⟨⟨j.val,h⟩, by simp [padded,h], by simp [weights,h]⟩
    · exact Or.inr ⟨by simp [padded,h], by simp [weights,h]⟩
  · intro v eval
    let e : Fin (n v) → Fin m := fun i => ⟨i.val,lt_of_lt_of_le i.isLt (hn v)⟩
    have hi : Function.Injective e := by
      intro i j h
      have hv : (e i).val = (e j).val := congrArg (fun z : Fin m => z.val) h
      exact Fin.ext hv
    let g : Fin m → K v := fun j => weights v j * eval (padded v j)
    calc
      ∑ j, g j = ∑ j ∈ Finset.univ.image e, g j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have h : ¬ j.val < n v := by
          intro h
          exact hj (Finset.mem_image.mpr ⟨⟨j.val,h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [g,weights,h]
      _ = ∑ i, g (e i) := Finset.sum_image hi.injOn
      _ = ∑ i, coeff v i * eval (sample v i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [g,e,weights,padded,i.isLt]

end Q484.TraceFull
