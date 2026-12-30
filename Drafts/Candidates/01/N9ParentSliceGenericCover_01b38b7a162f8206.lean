import Mathlib

theorem Q484.Local.n9ParentSliceGenericCover : ∀ {Y H : Type} [TopologicalSpace Y] [T0Space Y] [QuasiSober Y]
    [TopologicalSpace.NoetherianSpace Y] (fs : List H) (cut : H → Set Y)
    (k : Fin fs.length) (p : Y) (hc : IsClosed (cut (fs.get k))),
    let T := closure ({p} : Set Y) ∩ cut (fs.get k)
    ∃ C : Finset Y,
      (∀ q : Y, q ∈ C ↔ ∃ D ∈ irreducibleComponents ↥T,
        closure ({q} : Set Y) = (Subtype.val : ↥T → Y) '' D) ∧
      ∀ y : Y, y ∈ T ↔ ∃ q ∈ C, y ∈ closure ({q} : Set Y) := by
  classical
  intro Y H inst t0 sober noeth fs cut k p hc T
  have hT : IsClosed T := isClosed_closure.inter hc
  have hirr (D : ↥(irreducibleComponents ↥T)) :
      IsIrreducible ((Subtype.val : ↥T → Y) '' D.val) :=
    D.property.1.image _ continuous_subtype_val.continuousOn
  let g : ↥(irreducibleComponents ↥T) → Y := fun D => (hirr D).genericPoint
  have hgen (D : ↥(irreducibleComponents ↥T)) :
      closure ({g D} : Set Y) = (Subtype.val : ↥T → Y) '' D.val :=
    (hirr D).closure_genericPoint (hT.isClosedMap_subtype_val _
      (isClosed_of_mem_irreducibleComponents _ D.property))
  have hfin : (irreducibleComponents ↥T).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  letI : Fintype ↥(irreducibleComponents ↥T) := hfin.fintype
  let C := (Set.finite_range g).toFinset
  have hmem (q : Y) : q ∈ C ↔ q ∈ Set.range g := Set.Finite.mem_toFinset _
  refine ⟨C, ?_, ?_⟩
  · intro q
    rw [hmem]
    constructor
    · rintro ⟨D, rfl⟩
      exact ⟨D.val, D.property, hgen D⟩
    · rintro ⟨D, hD, hq⟩
      let E : ↥(irreducibleComponents ↥T) := ⟨D, hD⟩
      have hg : IsGenericPoint (g E) ((Subtype.val : ↥T → Y) '' D) := hgen E
      exact ⟨E, hg.eq (show IsGenericPoint q ((Subtype.val : ↥T → Y) '' D) from hq)⟩
  · intro y
    constructor
    · intro hy
      let z : ↥T := ⟨y, hy⟩
      let D : ↥(irreducibleComponents ↥T) :=
        ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
      refine ⟨g D, (hmem _).mpr ⟨D, rfl⟩, ?_⟩
      rw [hgen]
      exact ⟨z, mem_irreducibleComponent, rfl⟩
    · rintro ⟨q, hq, hy⟩
      obtain ⟨D, rfl⟩ := (hmem q).mp hq
      rw [hgen] at hy
      obtain ⟨z, _, rfl⟩ := hy
      exact z.property
