import Mathlib
namespace Q484.N5Rect
open Module

theorem bench18_B27 {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] (S : Submodule K V) (f : V →ₗ[K] W)
    (h : S ≤ LinearMap.ker f) :
    finrank K (LinearMap.range f) + finrank K S ≤ finrank K V := by
  exact (Nat.add_le_add_left (Submodule.finrank_mono h) _).trans_eq
    (LinearMap.finrank_range_add_finrank_ker f)
end Q484.N5Rect
