import Mathlib

namespace Q484.Height.GeoN29

theorem liftGenerator {k L V H E D : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α u : E)
    (span : ∃ r s : ℚ, u = algebraMap ℚ E r + algebraMap ℚ E s * α)
    (T₀ : Module.End k V)
    (hlift : ∀ x, e (T₀.baseChange L x) = P (MulOpposite.op (ι α)) (e x)) :
    ∃ T : Module.End k V, ∀ x, e (T.baseChange L x) = P (MulOpposite.op (ι u)) (e x) := by
  letI : Algebra ℚ (Module.End k V) := Algebra.compHom (Module.End k V) (algebraMap ℚ k)
  have hc (x y : E) : Commute (ι x) (ι y) := by
    change ι x * ι y = ι y * ι x
    rw [← map_mul, ← map_mul, mul_comm x y]
  let read := P.comp (ι.toOpposite hc).toRingHom
  let push : Module.End k V →+* Module.End L H :=
    (e.conjAlgEquiv L).toAlgHom.toRingHom.comp (Module.End.baseChangeHom k L V).toRingHom
  have act (T : Module.End k V) (x : TensorProduct k L V) :
      push T (e x) = e (T.baseChange L x) := by
    change e (T.baseChange L (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have base : push T₀ = read α := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (act T₀ x).trans (hlift x)
  have rat : push.comp (algebraMap ℚ (Module.End k V)) = read.comp (algebraMap ℚ E) :=
    Subsingleton.elim _ _
  have same (r : ℚ) : push (algebraMap ℚ (Module.End k V) r) = read (algebraMap ℚ E r) :=
    DFunLike.congr_fun rat r
  obtain ⟨r, s, hu⟩ := span
  let T := algebraMap ℚ (Module.End k V) r + algebraMap ℚ (Module.End k V) s * T₀
  have h : push T = read u := by
    unfold T
    rw [hu, map_add push, map_mul push, same, same, base, map_add read, map_mul read]
  exact ⟨T, fun x => (act T x).symm.trans (DFunLike.congr_fun h (e x))⟩

end Q484.Height.GeoN29
