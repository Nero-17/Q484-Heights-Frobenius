import Mathlib

namespace Q484.Height.GeoN29

theorem alphaColumns {E D K H : Type} [Field E] [Algebra ℚ E] [DivisionRing D]
    [Algebra ℚ D] [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End K H) (b : Module.Basis (Fin 2) K H)
    (u α : E) (r s : ℚ) (a : K)
    (coord : α = algebraMap ℚ E r + algebraMap ℚ E s * u)
    (h₀ : P (MulOpposite.op (ι u)) (b 0) = a • b 0)
    (h₁ : P (MulOpposite.op (ι u)) (b 1) = (-a) • b 1) :
    P (MulOpposite.op (ι α)) (b 0) = (algebraMap ℚ K r + algebraMap ℚ K s * a) • b 0 ∧
    P (MulOpposite.op (ι α)) (b 1) = (algebraMap ℚ K r - algebraMap ℚ K s * a) • b 1 := by
  have hc (x y : E) : Commute (ι x) (ι y) := by
    change ι x * ι y = ι y * ι x
    rw [← map_mul, ← map_mul, mul_comm x y]
  let read := P.comp (ι.toOpposite hc).toRingHom
  have rat : read.comp (algebraMap ℚ E) =
      (algebraMap K (Module.End K H)).comp (algebraMap ℚ K) := Subsingleton.elim _ _
  have scalar (q : ℚ) (v : H) : read (algebraMap ℚ E q) v = algebraMap ℚ K q • v := by
    have eq : read (algebraMap ℚ E q) = algebraMap K (Module.End K H) (algebraMap ℚ K q) :=
      DFunLike.congr_fun rat q
    rw [eq]
    rfl
  have act (v : H) : read α v = algebraMap ℚ K r • v + algebraMap ℚ K s • read u v := by
    rw [coord, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, scalar, scalar]
  change read u (b 0) = _ at h₀
  change read u (b 1) = _ at h₁
  change read α (b 0) = _ ∧ read α (b 1) = _
  rw [act, act, h₀, h₁, smul_smul, smul_smul, mul_neg, sub_eq_add_neg, add_smul, add_smul]
  exact ⟨rfl, rfl⟩

end Q484.Height.GeoN29
