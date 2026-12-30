import Mathlib

open CategoryTheory
namespace Q484.Height.GeoN29

theorem fixedSections {C M : Type*} [Category C] [Category M]
    (red : C ⥤ M) {O T : C} {U Y : M} (tm : red.obj T ≅ Y)
    (base : U ⟶ red.obj O) {A B G H W K : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    (pt : (U ⟶ Y) → W) (pointT : (U ⟶ red.obj T) → H)
    (liftT : B → (O ⟶ T)) (r : A →+ G) (s : B →+ H) (φ : A →+ B) (q : G →+ H)
    (src : G ≃+ W) (β : AddMonoid.End W) (b dst₀ dst : H ≃+ W)
    (sur : Function.Surjective r) (comm : ∀ z, q (r z) = s (φ z))
    (mark : ∀ x, b (q x) = β (src x))
    (uniq : ∀ d : H ≃+ W, (∀ x, d (q x) = β (src x)) → d = b)
    (coords : W → Bool → K) (change : H → Bool → K)
    (inj : Set.InjOn coords {x | x ≠ 0})
    (xy : ∀ x, x ≠ 0 → coords (b x) = change x)
    (chart : ∀ x, q x ≠ 0 → coords (dst₀ (q x)) = change (q x))
    (readT : ∀ P, pt (P ≫ tm.hom) = dst₀ (pointT P))
    (specialize : ∀ w, pointT (base ≫ red.map (liftT w)) = s w)
    (matchD : ∀ z, dst (s (φ z)) = β (src (r z))) :
    dst₀ = dst ∧ ∀ w, pt (base ≫ red.map (liftT w) ≫ tm.hom) = dst (s w) := by
  have original : dst₀ = b := by
    apply uniq
    intro x
    rw [← mark x]
    by_cases h : q x = 0
    · rw [h, map_zero, map_zero]
    · apply inj
      · exact fun hz => h (dst₀.injective (hz.trans (map_zero dst₀).symm))
      · exact fun hz => h (b.injective (hz.trans (map_zero b).symm))
      · exact (chart x h).trans (xy (q x) h).symm
  have chosen : dst = b := by
    apply uniq
    intro x
    obtain ⟨z, rfl⟩ := sur x
    rw [comm, matchD]
  refine ⟨original.trans chosen.symm, ?_⟩
  intro w
  rw [← Category.assoc, readT, specialize, original, chosen]

end Q484.Height.GeoN29
