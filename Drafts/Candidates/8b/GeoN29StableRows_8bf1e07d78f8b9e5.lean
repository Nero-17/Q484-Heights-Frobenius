import GeoN29StableLift

namespace Q484.Height.GeoN29

theorem stableRows {k L V H E D : Type} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α : E) (T₀ : Module.End k V)
    (F : H ≃ₗ[L] H) (R : H →ₗ[L] TensorProduct k L V)
    (b : Module.Basis (Fin 2) k V) (w : Module.Basis (Fin 2) L H)
    (X Y S U : Matrix (Fin 2) (Fin 2) L)
    (stable : ∀ z, e.symm z = R (F.symm z))
    (hx : X = (LinearMap.toMatrix (b.baseChange L) (b.baseChange L) (T₀.baseChange L)).transpose)
    (hy : Y = (LinearMap.toMatrix w w (P (MulOpposite.op (ι α)))).transpose)
    (hs : S = (LinearMap.toMatrix w (b.baseChange L) R).transpose)
    (hu : U = (LinearMap.toMatrix w w F.toLinearMap).transpose)
    (comm : Commute Y U) (square : S * X = Y * S) :
    ∀ x, e (T₀.baseChange L x) = P (MulOpposite.op (ι α)) (e x) := by
  apply stableLift ι P e α T₀ F R stable
  · have h := congrArg Matrix.transpose comm.eq
    rw [hy, hu, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose] at h
    have hmap : F.toLinearMap.comp (P (MulOpposite.op (ι α))) =
        (P (MulOpposite.op (ι α))).comp F.toLinearMap := by
      apply (LinearMap.toMatrix w w).injective
      rw [LinearMap.toMatrix_comp w w w, LinearMap.toMatrix_comp w w w]
      simpa only [Matrix.transpose_transpose] using h
    exact fun z => DFunLike.congr_fun hmap z
  · have h := congrArg Matrix.transpose square
    rw [hx, hy, hs, Matrix.transpose_mul, Matrix.transpose_mul] at h
    have hmap : (T₀.baseChange L).comp R = R.comp (P (MulOpposite.op (ι α))) := by
      apply (LinearMap.toMatrix w (b.baseChange L)).injective
      rw [LinearMap.toMatrix_comp _ (b.baseChange L), LinearMap.toMatrix_comp _ w]
      simpa only [Matrix.transpose_transpose] using h
    exact fun z => DFunLike.congr_fun hmap z

end Q484.Height.GeoN29
