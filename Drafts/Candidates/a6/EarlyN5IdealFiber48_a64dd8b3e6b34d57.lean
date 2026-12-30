import Mathlib

namespace Q484.Tensor

theorem earlyN5IdealFiber48 {X Label K : Type} [Fintype X] [Field K]
    (cell : X → Label) (label : Label) (box : Submodule K (X → K))
    (hbox : ∀ x, x ∈ box ↔ ∀ i, cell i ≠ label → x i = 0)
    (A B : Matrix X X K)
    (hA : ∀ i j, A i j ≠ 0 → cell i = cell j)
    (hB : ∀ i j, B i j ≠ 0 → cell i = cell j) :
    (∀ x ∈ box, A.mulVecLin x ∈ box) ∧
    (∀ x ∈ box, B.mulVecLin x ∈ box) ∧
    ∀ C D : Module.End K box,
      (∀ x : box, box.subtype (C x) = A.mulVecLin x.val) →
      (∀ x : box, box.subtype (D x) = B.mulVecLin x.val) →
      Module.finrank K (LinearMap.range (C - D)) ≤ (A - B).rank := by
  have stable (M : Matrix X X K) (hm : ∀ i j, M i j ≠ 0 → cell i = cell j)
      (x : X → K) (hx : x ∈ box) : M.mulVecLin x ∈ box := by
    refine (hbox _).mpr ?_
    intro i hi
    change (∑ j, M i j * x j) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : M i j = 0
    · rw [h, zero_mul]
    · rw [(hbox x).mp hx j (fun hj => hi ((hm i j h).trans hj)), mul_zero]
  refine ⟨stable A hA, stable B hB, ?_⟩
  intro C D hC hD
  let f : LinearMap.range (C - D) →ₗ[K] LinearMap.range (A - B).mulVecLin :=
    (box.subtype.comp (LinearMap.range (C - D)).subtype).codRestrict
      (LinearMap.range (A - B).mulVecLin) (by
        intro y
        obtain ⟨x, hx⟩ := y.property
        refine ⟨x.val, ?_⟩
        change (A - B).mulVecLin x.val = box.subtype y.val
        rw [← hx, LinearMap.sub_apply, map_sub, hC x, hD x]
        simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec])
  have hi : Function.Injective f := by
    intro x y h
    have heq := congrArg (fun z : LinearMap.range (A - B).mulVecLin => z.val) h
    change x.val.val = y.val.val at heq
    exact Subtype.ext (Subtype.ext heq)
  exact LinearMap.finrank_le_finrank_of_injective hi

end Q484.Tensor
