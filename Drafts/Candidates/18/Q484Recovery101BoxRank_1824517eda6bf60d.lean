import Mathlib

namespace Q484.Tensor
open Module

theorem recovery101BoxRank {K E X Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (box : Submodule K E) (basis : Basis Y K box)
    (C : Matrix X Y K) (R : Matrix Y X K) (rc : R * C = 1)
    (A B : Module.End K box) (P Q : Matrix X X K)
    (hp : C * (LinearMap.toMatrix basis basis A) * R = P)
    (hq : C * (LinearMap.toMatrix basis basis B) * R = Q) :
    (P - Q).rank = finrank K (LinearMap.range (A - B)) := by
  have transport : C * (LinearMap.toMatrix basis basis (A - B)) * R = P - Q := by
    rw [map_sub, Matrix.mul_sub, Matrix.sub_mul, hp, hq]
  have recover : R * (P - Q) * C = LinearMap.toMatrix basis basis (A - B) := by
    rw [← transport, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rc, Matrix.one_mul,
      Matrix.mul_assoc, rc, Matrix.mul_one]
  calc
    (P - Q).rank = (LinearMap.toMatrix basis basis (A - B)).rank := by
      apply le_antisymm
      · calc
          _ = (C * LinearMap.toMatrix basis basis (A - B) * R).rank :=
            congrArg Matrix.rank transport.symm
          _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      · calc
          _ = (R * (P - Q) * C).rank := congrArg Matrix.rank recover.symm
          _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ = _ := by
      rw [Matrix.rank_eq_finrank_range_toLin _ basis basis, LinearMap.toMatrix_toLin]

end Q484.Tensor
