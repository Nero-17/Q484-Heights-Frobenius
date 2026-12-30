import Q484.Unnumbered20.SubActualNext

open Q484.Tensor Q484.Stopping Q484.MovingCompare Module Filter
open scoped Classical
theorem Q484.Tensor.u27ActualMarginToLarge : (open Q484.Tensor Q484.Stopping Q484.MovingCompare Module Filter in open scoped Classical in
(∀ (r : ℕ → ℝ), Tendsto r atTop atTop →
  ∀ᶠ i in atTop, ∀ {n N : ℕ} [NeZero N]
    (W : Submodule ℚ (Fin 3 × Fin 3 → ℚ))
    (b : Basis (Fin n) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) (t : Basis (Fin n) ℤ T)
    (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (B : ℕ), 0 < B → (∀ j, ‖(t j).val.val‖ ≤ (B : ℝ)) →
    r i * (B : ℝ)^n ≤ ((S ⊔ T.map ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index : ℝ) →
    1 < (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index ∧
    B^n ≤ (S ⊔ AddSubgroup.closure (Set.range fun j => reduceIntegral N (t j).val.val)).index)) := by
  intro r hr
  filter_upwards [hr.eventually (eventually_gt_atTop ((3 : ℝ)^9))] with i hi
  intro n N _ W b T t S B hB hb margin
  constructor
  · have hpos := Nat.pos_of_ne_zero (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index_ne_zero_of_finite
    by_contra h
    have he : (S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index = 1 := by omega
    exact (not_lt_of_ge margin) (subActualNext W b T t S he (B : ℝ) (by exact_mod_cast hB) hb (r i) hi)
  · let f : lattice W →+ (Fin 3 × Fin 3 → ZMod N) :=
      (reduceIntegral N).comp (lattice W).toAddSubgroup.subtype
    have bound : B^n ≤ (S ⊔ T.map f).index := by
      have h1 : (1 : ℝ) ≤ r i := le_trans (by norm_num : (1 : ℝ) ≤ 3^9) hi.le
      have hh : (B : ℝ)^n ≤ ((S ⊔ T.map f).index : ℝ) :=
        (le_mul_of_one_le_left (by positivity) h1).trans margin
      exact_mod_cast hh
    have hle : AddSubgroup.closure (Set.range fun j => reduceIntegral N (t j).val.val) ≤ T.map f := by
      apply (AddSubgroup.closure_le (T.map f)).2
      rintro _ ⟨j, rfl⟩
      exact ⟨(t j).val, (t j).property, rfl⟩
    have hsup : S ⊔ AddSubgroup.closure (Set.range fun j => reduceIntegral N (t j).val.val) ≤ S ⊔ T.map f :=
      sup_le_sup le_rfl hle
    exact bound.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (S ⊔ AddSubgroup.closure (Set.range fun j => reduceIntegral N (t j).val.val)).index_ne_zero_of_finite)
      (AddSubgroup.index_dvd_of_le hsup))
