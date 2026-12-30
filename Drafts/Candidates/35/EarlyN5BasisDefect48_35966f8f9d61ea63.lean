import Mathlib.LinearAlgebra.Matrix.Rank

namespace Q484.Unnumbered20

theorem earlyN5BasisDefect48
    {K V I X : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype I] [Fintype X] [DecidableEq X]
    (e : I ≃ X) (basis : Module.Basis X K V) (box : Submodule K V)
    (A B : Matrix I I K) (P Q : Module.End K V) (p q : Module.End K box)
    (left : ∀ i j, basis.repr (P (basis (e j))) (e i) = A i j)
    (right : ∀ i j, basis.repr (Q (basis (e j))) (e i) = B i j)
    (hp : ∀ x : box, box.subtype (p x) = P (box.subtype x))
    (hq : ∀ x : box, box.subtype (q x) = Q (box.subtype x)) :
    LinearMap.toMatrix basis basis (P - Q) = (A - B).reindex e e ∧
    Module.finrank K (LinearMap.range (P - Q)) = (A - B).rank ∧
    Module.finrank K (LinearMap.range (p - q)) ≤ ((A - B).reindex e e).rank := by
  have he : LinearMap.toMatrix basis basis (P - Q) = (A - B).reindex e e := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [map_sub, Matrix.sub_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      left, right]
    simp [Matrix.reindex_apply]
  have hr : ((A - B).reindex e e).rank = Module.finrank K (LinearMap.range (P - Q)) := by
    rw [← he, Matrix.rank_eq_finrank_range_toLin _ basis basis, Matrix.toLin_toMatrix]
  refine ⟨he, hr.symm.trans (Matrix.rank_reindex e e _), ?_⟩
  have hsub : (LinearMap.range (p - q)).map box.subtype ≤ LinearMap.range (P - Q) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨box.subtype x, ?_⟩
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hp, hq]
  rw [hr]
  exact (Submodule.equivMapOfInjective box.subtype box.subtype_injective
    (LinearMap.range (p - q))).finrank_eq.le.trans (Submodule.finrank_mono hsub)

end Q484.Unnumbered20
