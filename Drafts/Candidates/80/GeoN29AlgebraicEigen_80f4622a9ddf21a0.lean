import GeoN29LiftGenerator
import GeoN32EigenMatrix
import GeoN36Columns

namespace Q484.Height.GeoN29

theorem algebraicEigen {k L V H E D : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (b : Module.Basis (Fin 2) k V) (e : TensorProduct k L V ≃ₗ[L] H)
    (α u : E) (span : ∃ r s : ℚ, u = algebraMap ℚ E r + algebraMap ℚ E s * α)
    (T₀ : Module.End k V)
    (hlift : ∀ x, e (T₀.baseChange L x) = P (MulOpposite.op (ι α)) (e x))
    (a : k) (sep : a ≠ -a)
    (square : ∀ x : H, P (MulOpposite.op (ι u)) (P (MulOpposite.op (ι u)) x) =
      (algebraMap k L a) ^ 2 • x)
    (ns : ∀ r : L, ¬ ∀ x : H, P (MulOpposite.op (ι u)) x = r • x) :
    ∃ d : Module.Basis (Fin 2) k V,
      P (MulOpposite.op (ι u)) (((d.baseChange L).map e) 0) =
        algebraMap k L a • (((d.baseChange L).map e) 0) ∧
      P (MulOpposite.op (ι u)) (((d.baseChange L).map e) 1) =
        (-algebraMap k L a) • (((d.baseChange L).map e) 1) := by
  obtain ⟨T, act⟩ := liftGenerator ι P e α u span T₀ hlift
  let v := fun x : V => e (TensorProduct.tmul k (1 : L) x)
  have inj : Function.Injective v := by
    intro x y h
    have he := e.injective h
    apply b.repr.injective
    ext i
    apply (algebraMap k L).injective
    have hi := congrArg (fun z => (b.baseChange L).repr z i) he
    simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def] using hi
  have sm (r : k) (x : V) : v (r • x) = algebraMap k L r • v x := by
    unfold v
    rw [← map_smul]
    apply congrArg e
    apply (b.baseChange L).repr.injective
    ext i
    simp [Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
  have eq (x : V) : v (T x) = P (MulOpposite.op (ι u)) (v x) := by
    simpa [v, LinearMap.baseChange_tmul] using act (TensorProduct.tmul k (1 : L) x)
  have sq (x : V) : T (T x) = a ^ 2 • x := by
    apply inj
    rw [eq, eq, square, sm, map_pow]
  have nonScalar (r : k) : ¬ ∀ x : V, T x = r • x := by
    intro hr
    apply ns (algebraMap k L r)
    have he : P (MulOpposite.op (ι u)) = algebraMap k L r • (LinearMap.id : H →ₗ[L] H) := by
      apply ((b.baseChange L).map e).ext
      intro i
      simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      exact (eq (b i)).symm.trans ((congrArg v (hr (b i))).trans (sm r (b i)))
    intro x
    rw [he]
    rfl
  have hd : Module.finrank k V = 2 := by simpa using Module.finrank_eq_card_basis b
  obtain ⟨d,diag,_⟩ := GeoN32EigenMatrix.eigenMatrix T a hd sq sep nonScalar
  obtain ⟨h₀,h₁⟩ := Q484.Height.GeoN36.columns T a d diag
  refine ⟨d, ?_, ?_⟩
  · simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    exact (eq (d 0)).symm.trans ((congrArg v h₀).trans (sm a (d 0)))
  · simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    simpa only [map_neg] using (eq (d 1)).symm.trans ((congrArg v h₁).trans (sm (-a) (d 1)))

end Q484.Height.GeoN29
