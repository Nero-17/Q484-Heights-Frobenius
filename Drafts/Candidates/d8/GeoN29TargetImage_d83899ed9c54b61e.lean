import Mathlib

open CategoryTheory
namespace Q484.Height.GeoN29

theorem targetImage {C M : Type*} [Category C] [Category M]
    (red : C ⥤ M) {O S T : C} {U Y : M} (f : S ⟶ T)
    (n : red.obj T ≅ Y) (base : U ⟶ red.obj O)
    {A B H W : Type} (pt : (U ⟶ Y) → W)
    (φ : A → B) (s : B → H) (dst : H → W)
    (liftS : A → (O ⟶ S)) (liftT : B → (O ⟶ T))
    (comp : ∀ z, liftS z ≫ f = liftT (φ z))
    (hT : ∀ w ∈ Set.range φ, pt (base ≫ red.map (liftT w) ≫ n.hom) = dst (s w)) :
    ∀ z, pt ((base ≫ red.map (liftS z)) ≫ red.map f ≫ n.hom) = dst (s (φ z)) := by
  intro z
  rw [Category.assoc, ← Category.assoc (red.map (liftS z)) (red.map f),
    ← Functor.map_comp, comp z]
  exact hT (φ z) ⟨z, rfl⟩

theorem fixedTargetMark {A B G H W : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    (r : A →+ G) (s : B →+ H) (φ : A →+ B) (q : G →+ H)
    (src : G ≃+ W) (dst : H ≃+ W) (β : AddMonoid.End W)
    (sur : Function.Surjective r) (comm : ∀ z, q (r z) = s (φ z))
    (uniq : ∀ b : H ≃+ W, (∀ x, b (q x) = β (src x)) → b = dst)
    (sections : (H ≃+ W) → Prop) (chosen : sections dst) :
    ∀ b : H ≃+ W, (∀ z, b (s (φ z)) = β (src (r z))) →
      b = dst ∧ sections b ∧
      ∀ z w, b (s (φ (z + w))) = β (src (r z)) + β (src (r w)) := by
  intro b matchD
  have eq : b = dst := by
    apply uniq b
    intro x
    obtain ⟨z, rfl⟩ := sur x
    rw [comm, matchD]
  refine ⟨eq, eq.symm ▸ chosen, ?_⟩
  intro z w
  rw [matchD, map_add, map_add, map_add]

end Q484.Height.GeoN29
