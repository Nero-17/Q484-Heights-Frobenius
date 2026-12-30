import Q484.Tensor.RoundStation
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Q484.Tensor
open scoped Matrix

theorem recovery104ImageProjection {Z I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J]
    (correction : Z → Matrix I I ℂ)
    (basis : ∀ z, Module.Basis J ℂ (LinearMap.range (correction z).mulVecLin))
    (orth : ∀ z, Orthonormal ℂ (fun j =>
      (WithLp.toLp 2 ((basis z j).val) : EuclideanSpace ℂ I))) :
    let L := fun z => Matrix.of (fun x j => (basis z j).val x)
    ∀ z, L z * ((L z).conjTranspose * correction z) = correction z := by
  classical
  intro L z
  have gram : (L z).conjTranspose * L z = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change dotProduct (star ((basis z i).val)) ((basis z j).val) = _
    rw [dotProduct_comm]
    exact orthonormal_iff_ite.mp (orth z) i j
  have fixed : (L z * (L z).conjTranspose).mulVecLin.comp
      (LinearMap.range (correction z).mulVecLin).subtype =
      (LinearMap.range (correction z).mulVecLin).subtype := by
    apply (basis z).ext
    intro j
    change (L z * (L z).conjTranspose) *ᵥ (L z).col j = (L z).col j
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      gram, Matrix.mul_one]
  rw [← Matrix.mul_assoc]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  exact DFunLike.congr_fun fixed
    ⟨(correction z).mulVecLin (Pi.single i 1), Pi.single i 1, rfl⟩

end Q484.Tensor
