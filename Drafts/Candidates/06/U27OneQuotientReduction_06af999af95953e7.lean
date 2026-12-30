import Mathlib

theorem Q484.Height.u27OneQuotientReduction : (open scoped Classical in (∀ {E G : Type*} [AddCommGroup E] [AddCommGroup G]
    (f : E →+ G) (T : AddSubgroup E) (S : AddSubgroup G),
    ∃ reduce : (E ⧸ T) →+ (G ⧸ (S ⊔ T.map f)),
      (∀ x : E, reduce (QuotientAddGroup.mk' T x) =
        QuotientAddGroup.mk' (S ⊔ T.map f) (f x)) ∧
      ((S ⊔ f.range).index = 1 → Function.Surjective reduce))) := by
  intro E G _ _ f T S
  have hle : T ≤ (S ⊔ T.map f).comap f := by
    intro x hx
    exact (show T.map f ≤ S ⊔ T.map f from le_sup_right) ⟨x, hx, rfl⟩
  refine ⟨QuotientAddGroup.map T (S ⊔ T.map f) f hle, fun _ => rfl, ?_⟩
  intro h y
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective (S ⊔ T.map f) y
  have hg : g ∈ S ⊔ f.range := by
    rw [AddSubgroup.index_eq_one.mp h]
    exact AddSubgroup.mem_top g
  obtain ⟨s, hs, z, hz, hsum⟩ := AddSubgroup.mem_sup.mp hg
  obtain ⟨x, rfl⟩ := hz
  refine ⟨QuotientAddGroup.mk' T x, ?_⟩
  change QuotientAddGroup.mk' (S ⊔ T.map f) (f x) = QuotientAddGroup.mk' (S ⊔ T.map f) g
  exact (QuotientAddGroup.mk'_eq_mk' (S ⊔ T.map f)).mpr
    ⟨s, (show S ≤ S ⊔ T.map f from le_sup_left) hs, (add_comm _ _).trans hsum⟩
