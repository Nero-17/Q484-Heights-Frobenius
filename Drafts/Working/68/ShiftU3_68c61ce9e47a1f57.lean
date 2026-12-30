import ShiftU3Scale
import ShiftU3Labels

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

def u3Perm {I : Type} {N : ℕ} (w : I → ZMod N)
    (T : (I → ZMod N) ≃+ (I → ZMod N)) : Equiv.Perm (FullGrid I N) where
  toFun y := (y.1, T y.2.1 + y.1.val • w, fun i => T (y.2.2 i))
  invFun y := (y.1, T.symm (y.2.1 - y.1.val • w), fun i => T.symm (y.2.2 i))
  left_inv := by
    rintro ⟨j, v, S⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => T.symm_apply_apply (S i)))
    exact (congrArg T.symm (add_sub_cancel_right (T v) (j.val • w))).trans
      (T.symm_apply_apply v)
  right_inv := by
    rintro ⟨j, v, S⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => T.apply_symm_apply (S i)))
    exact (congrArg (fun z => z + j.val • w) (T.apply_symm_apply (v - j.val • w))).trans
      (sub_add_cancel v (j.val • w))

end Q484.Readout
