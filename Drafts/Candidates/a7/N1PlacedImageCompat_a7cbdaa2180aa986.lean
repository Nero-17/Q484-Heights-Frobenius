import Q484.Tensor.ProbeMergedNormal
import Q484.Spectral.IncidentProduct

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical

theorem n1PlacedImageCompat : (∀ (T : ImageTarget) {R : Type} [Fintype R] [Nontrivial R] (y : R → T.Y),
  Function.Injective y →
  ∀ (H : OrdinarySystem R) (t : ℝ), 0 ≤ t →
  (∀ (J : Type) [Fintype J] (j : J → R), Function.Injective j →
    ∀ (D : J → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost J (y ∘ j) D V = t * (log (H.placed j D V) / log 2)) →
  (∀ (J : Type) [Fintype J] (j : J → R), Function.Injective j →
    ∀ (I : Type) [Fintype I] (e : I → J), Function.Surjective e →
    ∀ (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost I ((y ∘ j) ∘ e) D V =
        T.cost J (y ∘ j) (incidenceBasis e D) (incidenceTensor e D V)) →
  ∀ (I : Type) [Fintype I] (g : I → R) (D : I → Type)
    [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    T.cost I (y ∘ g) D V = t * (log (H.placed g D V) / log 2)) := by
  intro T R _ _ y _ H t _ insert group I _ g D _ V hV
  have compose (J : Type) [Fintype J] (j : J → R) (hj : Function.Injective j)
      (e : I → J) (he : Function.Surjective e) :
      T.cost I (y ∘ (j ∘ e)) D V = t * (log (H.placed (j ∘ e) D V) / log 2) := by
    have hn : incidenceTensor e D V ≠ 0 := by
      intro h
      apply hV
      funext i
      exact congrFun h (incidenceEquiv e D i)
    refine (group J j hj I e he D V hV).trans ?_
    refine (insert J j hj (incidenceBasis e D) (incidenceTensor e D V) hn).trans ?_
    apply congrArg (fun a : ℝ => t * (log a / log 2))
    unfold OrdinarySystem.placed
    exact H.relabel (D := incidenceBasis j (incidenceBasis e D))
      (E := incidenceBasis (j ∘ e) D) (probePlacedCompEquiv j e D)
      (incidenceTensor (j ∘ e) D V)
  let _ : Fintype ↥(Set.range g) := (Set.finite_range g).fintype
  let e : I → ↥(Set.range g) := fun i => ⟨g i, i, rfl⟩
  have he : Function.Surjective e := by
    rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  exact compose ↥(Set.range g) Subtype.val Subtype.val_injective e he

end Q484.Tensor
