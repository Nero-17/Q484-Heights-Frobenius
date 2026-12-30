import Q484.Unnumbered20.SubActualNext
open Q484.Tensor Q484.Stopping Q484.MovingCompare Module
open scoped Classical
theorem Q484.Tensor.u27ActualPointwisePrice53 :
    ∀ {n N B : ℕ} [NeZero N]
      (W : Submodule ℚ ((Fin 3 × Fin 3) → ℚ))
      (T : AddSubgroup (lattice W)) (t : Basis (Fin (n+1)) ℤ T)
      (S : AddSubgroup ((Fin 3 × Fin 3) → ZMod N))
      (g : ((Fin 3 × Fin 3) → ZMod N) ≃+ ((Fin 3 × Fin 3) → ZMod N)),
      0 < B →
      (∀ r : ℝ, 3^9 < r →
        (((S.map g.toAddMonoidHom ⊔ AddSubgroup.closure
          (Set.range fun j => reduceIntegral N (t j).val.val)).index) : ℝ) <
          r * (B : ℝ)^(n+1)) →
      (((S.map g.toAddMonoidHom ⊔ T.map
        ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index) : ℝ) ≤
        3^9 * (B : ℝ)^(n+1) := by
  intro n N B _ W T t S g hB upper
  let f : lattice W →+ ((Fin 3 × Fin 3) → ZMod N) :=
    (reduceIntegral N).comp (lattice W).toAddSubgroup.subtype
  let G := AddSubgroup.closure (Set.range fun j => reduceIntegral N (t j).val.val)
  have hin : G ≤ T.map f := by
    apply (AddSubgroup.closure_le (T.map f)).2
    rintro _ ⟨j,rfl⟩
    exact ⟨(t j).val,(t j).property,rfl⟩
  have hsup : S.map g.toAddMonoidHom ⊔ G ≤ S.map g.toAddMonoidHom ⊔ T.map f :=
    sup_le_sup le_rfl hin
  have hidx := Nat.le_of_dvd (Nat.pos_of_ne_zero
    (S.map g.toAddMonoidHom ⊔ G).index_ne_zero_of_finite)
    (AddSubgroup.index_dvd_of_le hsup)
  let D : ℝ := ((S.map g.toAddMonoidHom ⊔ T.map f).index : ℝ)
  have hd : D ≤ ((S.map g.toAddMonoidHom ⊔ G).index : ℝ) := Nat.cast_le.mpr hidx
  change D ≤ 3^9 * (B : ℝ)^(n+1)
  have hpos : 0 < (B : ℝ)^(n+1) := by positivity
  by_contra! h
  have hr := (lt_div_iff₀ hpos).mpr h
  have bad := upper (D / (B : ℝ)^(n+1)) hr
  rw [div_mul_cancel₀ _ hpos.ne'] at bad
  exact (not_lt_of_ge hd) bad
