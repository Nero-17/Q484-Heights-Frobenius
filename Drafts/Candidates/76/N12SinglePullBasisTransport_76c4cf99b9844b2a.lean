import Q484.QuantFull.SideBudget

open Q484.MovingCompare Q484.Stopping Q484.QuantTheta
open scoped Classical

theorem Q484.HeightGrid.singlePullBasisTransportN12 :
    ∀ {J κ : Type} [Fintype J] [Fintype κ] (idx : J ≃ κ)
      (V : Submodule ℚ (κ → ℚ)) {w height : ℕ},
    Module.finrank ℚ V < w → V ≠ ⊥ →
    (∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice V),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      V = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ))) →
    Module.finrank ℚ (pull idx V) < w ∧ pull idx V ≠ ⊥ ∧
    (∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice (pull idx V)),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      pull idx V = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ))) := by
  intro J κ _ _ idx V w height hv hne basis
  let τ : V ≃ₗ[ℚ] (pull idx V) :=
    { toFun := fun u => ⟨u.val ∘ idx, by
        change (u.val ∘ idx) ∘ idx.symm ∈ V
        simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using u.property⟩
      invFun := fun u => ⟨u.val ∘ idx.symm,u.property⟩
      left_inv := by intro u; ext j; simp
      right_inv := by intro u; ext j; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨?_, ?_, ?_⟩
  · rw [← τ.finrank_eq]
    exact hv
  · intro hz
    apply hne
    apply eq_bot_iff.mpr
    intro x hx
    have hm : x ∘ idx ∈ pull idx V := (τ ⟨x,hx⟩).property
    rw [hz, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    funext i
    simpa using congrFun hm (idx.symm i)
  · obtain ⟨r,B,hb,hs⟩ := basis
    refine ⟨r, B.map (latticeEquiv idx V), ?_, ?_⟩
    · intro i a
      change |(B i).val (idx a)| ≤ _
      exact hb i (idx a)
    · let p : (κ → ℚ) →ₗ[ℚ] (J → ℚ) :=
        { toFun := fun x => x ∘ idx
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have he : pull idx V = V.map p := by
        apply le_antisymm
        · intro x hx
          refine ⟨x ∘ idx.symm,hx,?_⟩
          change (x ∘ idx.symm) ∘ idx = x
          funext i
          simp
        · rintro _ ⟨x,hx,rfl⟩
          exact (τ ⟨x,hx⟩).property
      refine he.trans ((congrArg (fun X : Submodule ℚ (κ → ℚ) => X.map p) hs).trans ?_)
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
