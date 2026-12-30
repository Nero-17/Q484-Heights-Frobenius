import Q484.MixedFull.DeletedRows
import Q484.Local.ReceivingCorrection

theorem Q484.Mixed.u10NodeWeightedPatch :
open scoped Classical in
∀ {F I V W : Type} [Field F] [Fintype I] [DecidableEq I]
    (L : V → Type) [∀ v, NormedField (L v)]
    (σ : ∀ v, F →+* L v)
    (ultra : ∀ v (a b : L v), ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (s : Finset W) (weight : ∀ v, W → L v)
    (Z : Matrix I I F) (bad : V → Finset I)
    (marked sample : ∀ v, W → Matrix I I (L v))
    (prec : ℝ)
    (he : ∀ v i, i ∉ bad v → ∀ j, σ v (Z i j) =
      (∑ u ∈ s, weight v u • marked v u) i j)
    (hw : ∀ v u, u ∈ s → ‖weight v u‖ ≤ 1)
    (herr : ∀ v u, u ∈ s → ∀ i, i ∉ bad v → ∀ j,
      ‖marked v u i j - sample v u i j‖ ≤ (2:ℝ)^(-40*prec)),
    let total := fun v => ∑ u ∈ s, weight v u • sample v u
    ∃ original : ∀ v, Matrix I I (L v),
      (∀ v i, i ∉ bad v → ∀ j, σ v (Z i j) = original v i j) ∧
      (∀ v i j, ‖(original v - total v) i j‖ ≤ (2:ℝ)^(-40*prec)) ∧
      (∀ v i, i ∈ bad v → ∀ j, original v i j = total v i j) := by
  classical
  intro F I V W _ _ _ L _ σ ultra s weight Z bad marked sample prec he hw herr
  let total := fun v => ∑ u ∈ s, weight v u • sample v u
  let original : ∀ v, Matrix I I (L v) := fun v => Matrix.of fun i j =>
    if i ∈ bad v then total v i j else σ v (Z i j)
  refine ⟨original, ?_, ?_, ?_⟩
  · intro v i hi j
    simp [original, hi]
  · intro v i j
    change ‖original v i j - total v i j‖ ≤ (2:ℝ)^(-40*prec)
    have hb : 0 ≤ (2:ℝ)^(-40*prec) := by positivity
    by_cases hi : i ∈ bad v
    · simpa [original, hi] using hb
    · change ‖(if i ∈ bad v then total v i j else σ v (Z i j)) - total v i j‖ ≤ _
      rw [if_neg hi, he v i hi j]
      simp only [total, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib]
      suffices h : ∀ t : Finset W, t ⊆ s →
          ‖∑ u ∈ t, (weight v u * marked v u i j - weight v u * sample v u i j)‖ ≤
            (2:ℝ)^(-40*prec) from h s (Finset.Subset.refl s)
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simpa using hb
      | @insert u t hu ih =>
        intro hsub
        have hus : u ∈ s := hsub (Finset.mem_insert_self u t)
        rw [Finset.sum_insert hu, ← mul_sub]
        apply (ultra v _ _).trans
        refine max_le ?_ (ih (Finset.Subset.trans (Finset.subset_insert u t) hsub))
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw v u hus)).trans (herr v u hus i hi j)
  · intro v i hi j
    change original v i j = total v i j
    simp [original, hi]
