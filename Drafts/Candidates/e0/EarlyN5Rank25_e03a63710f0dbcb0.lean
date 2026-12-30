import JV10ShiftWord1720

namespace Q484.Tensor
open Module

private theorem earlyProductLoss25 {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (a b x y : Module.End K V) :
    finrank K (LinearMap.range (a * x - b * y)) ≤
      finrank K (LinearMap.range (a - b)) + finrank K (LinearMap.range (x - y)) := by
  have h : LinearMap.range (a * x - b * y) ≤
      LinearMap.range (a - b) ⊔ (LinearMap.range (x - y)).map b := by
    rintro _ ⟨z, rfl⟩
    refine Submodule.mem_sup.mpr ⟨(a - b) (x z), ⟨x z, rfl⟩,
      b ((x - y) z), ⟨(x - y) z, ⟨z, rfl⟩, rfl⟩, ?_⟩
    simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
    abel
  apply (Submodule.finrank_mono h).trans
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (a - b))
    ((LinearMap.range (x - y)).map b)
  have hmap := Submodule.finrank_map_le b (LinearMap.range (x - y))
  omega

theorem earlyN5Rank25 {K E Register Shift : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (box : Submodule K E)
    (coupling replacement : Bool → Module.End K box)
    (shift changed : Register → Shift → Module.End K box)
    (word : List (Bool ⊕ (Register × Shift))) :
    finrank K (LinearMap.range
      (boxWord1712 box coupling shift word - boxWord1712 box replacement changed word)) ≤
      (word.map (fun letter => finrank K (LinearMap.range
        (Sum.elim coupling (fun u : Register × Shift => shift u.1 u.2) letter -
         Sum.elim replacement (fun u : Register × Shift => changed u.1 u.2) letter)))).sum := by
  unfold boxWord1712
  induction word with
  | nil => simp
  | cons letter word ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (earlyProductLoss25 _ _ _ _).trans (Nat.add_le_add_left ih _)

end Q484.Tensor
