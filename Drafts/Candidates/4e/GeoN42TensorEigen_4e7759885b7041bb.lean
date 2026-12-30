import GeoN41TensorLift
import GeoN29AlgebraicEigen

namespace Q484.Height.GeoN42

theorem tensorEigen : ∀ {k L V H E D : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module L H]
    [Field E] [Algebra ℚ E] [DivisionRing D] [Algebra ℚ D]
    (ι : E →ₐ[ℚ] D) (P : Dᵐᵒᵖ →+* Module.End L H)
    (e : TensorProduct k L V ≃ₗ[L] H) (α u : E)
    (span : ∃ r s : ℚ, u = algebraMap ℚ E r + algebraMap ℚ E s * α)
    (T₀ : Module.End k V)
    (w₀ : Module.Basis (Fin 2) k V) (a : (L × L) ≃ₗ[L] H)
    (w : Module.Basis (Fin 2) L H)
    (base : w = (w₀.baseChange L).map e)
    (frame : w = (Module.Basis.finTwoProd L).map a)
    (Z : Matrix (Fin 2) (Fin 2) L)
    (Test : (Matrix (Fin 2) (Fin 2) L → Prop) → Prop)
    (hz : ∀ Q, Test Q → Q Z)
    (test : ∀ Q : Matrix (Fin 2) (Fin 2) L → Prop,
      (∀ {K U W : Type} [AddCommGroup K] [Module L K]
        [AddCommGroup U] [Module L U] [AddCommGroup W] [Module L W]
        (B : Submodule L U) (B' : Submodule L W)
        (cycles : U →ₗ[L] W) (descend : B ≤ B'.comap cycles)
        (src : H ≃ₗ[L] (U ⧸ B)) (dst : K ≃ₗ[L] (W ⧸ B'))
        (refineMap : H ≃ₗ[L] K) (coverMap : H →ₗ[L] K),
        P (MulOpposite.op (ι α)) = refineMap.symm.toLinearMap.comp coverMap →
        coverMap = dst.symm.toLinearMap.comp ((B.mapQ B' cycles descend).comp src.toLinearMap) →
        ∀ (x : Fin 2 → U) (y : Fin 2 → W),
        (∀ i, src (w i) = Submodule.Quotient.mk (x i)) →
        (∀ i, dst (refineMap (e (TensorProduct.tmul k 1 (T₀ (w₀ i))))) = Submodule.Quotient.mk (y i)) →
        (∀ i, cycles (x i) - y i ∈ B') →
        Q (!![((a.trans refineMap).symm (coverMap (a (1,0)))).1,
               ((a.trans refineMap).symm (coverMap (a (1,0)))).2;
               ((a.trans refineMap).symm (coverMap (a (0,1)))).1,
               ((a.trans refineMap).symm (coverMap (a (0,1)))).2])) → Test Q)
    (λ₀ : k) (sep : λ₀ ≠ -λ₀)
    (square : ∀ x : H, P (MulOpposite.op (ι u)) (P (MulOpposite.op (ι u)) x) =
      (algebraMap k L λ₀) ^ 2 • x)
    (ns : ∀ r : L, ¬ ∀ x : H, P (MulOpposite.op (ι u)) x = r • x),
    Z = (LinearMap.toMatrix w w (P (MulOpposite.op (ι α)))).transpose ∧
    ∃ d : Module.Basis (Fin 2) k V,
      P (MulOpposite.op (ι u)) (((d.baseChange L).map e) 0) =
        algebraMap k L λ₀ • (((d.baseChange L).map e) 0) ∧
      P (MulOpposite.op (ι u)) (((d.baseChange L).map e) 1) =
        (-algebraMap k L λ₀) • (((d.baseChange L).map e) 1) := by
  intro k L V H E D _ _ _ _ _ _ _ _ _ _ _ _ ι P e α u span T₀ w₀ a w base frame Z Test hz test λ₀ sep square ns
  obtain ⟨⟨T, act⟩, row⟩ := Q484.Height.GeoN41.tensorLift ι P e α u span T₀ w₀ a w base frame Z Test hz test
  refine ⟨row, Q484.Height.GeoN29.algebraicEigen ι P w₀ e u u ?_ T act λ₀ sep square ns⟩
  exact ⟨0, 1, by simp⟩

end Q484.Height.GeoN42
