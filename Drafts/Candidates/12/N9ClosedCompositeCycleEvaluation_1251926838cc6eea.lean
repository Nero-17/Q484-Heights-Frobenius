import N9ClosedImmersionCyclePushforward

open CategoryTheory AlgebraicGeometry Function.locallyFinsuppWithin
open scoped Classical
namespace Q484.Local

theorem n9ClosedCompositeCycleEvaluation
    {Z R B : Scheme.{0}} (t : Z ⟶ R) [IsClosedImmersion t]
    (j : R ⟶ B) [IsClosedImmersion j] :
    let w := fun (X : Scheme.{0}) (x : X) => topologicalKrullDim ↥(closure ({x} : Set X))
    (∀ D : AlgebraicCycle Z ℕ,
      AlgebraicCycle.map j (w R) (w B) (AlgebraicCycle.map t (w Z) (w R) D) =
        AlgebraicCycle.map (t ≫ j) (w Z) (w B) D) ∧
    ∀ (C : Finset B) (z : ↥C → Z) (l : ↥C → ℕ)
      (pairing : AlgebraicCycle B ℕ →+ ℤ),
      pairing (AlgebraicCycle.map j (w R) (w B)
        (AlgebraicCycle.map t (w Z) (w R)
          (∑ q : ↥C, single (z q) (l q) : AlgebraicCycle Z ℕ))) =
        ∑ q : ↥C, pairing (single (j (t (z q))) (l q)) := by
  intro w
  have atImage {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f]
      (D : AlgebraicCycle X ℕ) (x : X) :
      AlgebraicCycle.map f (w X) (w Y) D (f x) = D x := by
    have h : (fun a : X => f a) ⁻¹' ({f x} : Set Y) = {x} := by
      ext a
      exact f.isClosedEmbedding.injective.eq_iff
    rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, h]
    have hc : AlgebraicCycle.mapCoeff f (w X) (w Y) x = 1 :=
      ((n9ClosedImmersionCyclePushforward f).1 x).2.2
    simp only [finsum_mem_singleton, hc,
      Nat.cast_one, mul_one]
  have outside {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f]
      (D : AlgebraicCycle X ℕ) (y : Y) (hy : y ∉ Set.range f) :
      AlgebraicCycle.map f (w X) (w Y) D y = 0 := by
    have h : (fun a : X => f a) ⁻¹' ({y} : Set Y) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hy ⟨x, hx⟩
    rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, h]
    simp
  have comp (D : AlgebraicCycle Z ℕ) :
      AlgebraicCycle.map j (w R) (w B) (AlgebraicCycle.map t (w Z) (w R) D) =
        AlgebraicCycle.map (t ≫ j) (w Z) (w B) D := by
    apply Function.locallyFinsuppWithin.ext
    intro y
    by_cases hy : y ∈ Set.range j
    · obtain ⟨x,rfl⟩ := hy
      rw [atImage j]
      by_cases hx : x ∈ Set.range t
      · obtain ⟨a,rfl⟩ := hx
        exact (atImage t D a).trans (atImage (t ≫ j) D a).symm
      · have hn : j x ∉ Set.range (t ≫ j) := by
          rintro ⟨a,ha⟩
          exact hx ⟨a,j.isClosedEmbedding.injective ha⟩
        exact (outside t D x hx).trans (outside (t ≫ j) D (j x) hn).symm
    · have hn : y ∉ Set.range (t ≫ j) := by
        rintro ⟨a,ha⟩
        exact hy ⟨t a,ha⟩
      exact (outside j _ y hy).trans (outside (t ≫ j) D y hn).symm
  refine ⟨comp, ?_⟩
  intro C z l pairing
  rw [comp]
  have h := (n9ClosedImmersionCyclePushforward (t ≫ j)).2 C z l
  exact (congrArg pairing h).trans (map_sum pairing _ _)

end Q484.Local
