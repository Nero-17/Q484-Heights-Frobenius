import GeoN29TwoClasses

namespace Q484.Height.GeoN29

theorem tensorNatural : ∀ {S R M H D : Type} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [AddCommGroup H] [Module R H]
    (w₀ : Module.Basis (Fin 2) S M) (e : TensorProduct S R M ≃ₗ[R] H)
    (a : (R × R) ≃ₗ[R] H) (w : Module.Basis (Fin 2) R H)
    (base : w = (w₀.baseChange R).map e)
    (frame : w = (Module.Basis.finTwoProd R).map a)
    (β : D) (T : D → Module.End S M) (pull : D → Module.End R H)
    (Z : Matrix (Fin 2) (Fin 2) R)
    (Test : (Matrix (Fin 2) (Fin 2) R → Prop) → Prop)
    (hz : ∀ Q, Test Q → Q Z)
    (test : ∀ Q : Matrix (Fin 2) (Fin 2) R → Prop,
      (∀ {K V W : Type} [AddCommGroup K] [Module R K]
        [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
        (B : Submodule R V) (B' : Submodule R W)
        (cycles : V →ₗ[R] W) (descend : B ≤ B'.comap cycles)
        (src : H ≃ₗ[R] (V ⧸ B)) (dst : K ≃ₗ[R] (W ⧸ B'))
        (refineMap : H ≃ₗ[R] K) (coverMap : H →ₗ[R] K),
        pull β = refineMap.symm.toLinearMap.comp coverMap →
        coverMap = dst.symm.toLinearMap.comp ((B.mapQ B' cycles descend).comp src.toLinearMap) →
        ∀ (x : Fin 2 → V) (y : Fin 2 → W),
        (∀ i, src (w i) = Submodule.Quotient.mk (x i)) →
        (∀ i, dst (refineMap (e (TensorProduct.tmul S 1 (T β (w₀ i))))) = Submodule.Quotient.mk (y i)) →
        (∀ i, cycles (x i) - y i ∈ B') →
        Q (!![((a.trans refineMap).symm (coverMap (a (1,0)))).1,
               ((a.trans refineMap).symm (coverMap (a (1,0)))).2;
               ((a.trans refineMap).symm (coverMap (a (0,1)))).1,
               ((a.trans refineMap).symm (coverMap (a (0,1)))).2])) → Test Q),
    (pull β).comp e.toLinearMap = e.toLinearMap.comp ((T β).baseChange R) ∧
    Z = (LinearMap.toMatrix w w (pull β)).transpose := by
  intro S R M H D _ _ _ _ _ _ _ w₀ e a w base frame β T pull Z Test hz test
  obtain ⟨cols, rows⟩ := twoClasses a w frame β pull
    (fun i => e (TensorProduct.tmul S 1 (T β (w₀ i)))) Z Test hz test
  refine ⟨?_, rows⟩
  apply (w₀.baseChange R).ext
  intro i
  have col := cols i
  rw [base, Module.Basis.map_apply, Module.Basis.baseChange_apply] at col
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.baseChange_apply,
    LinearMap.baseChange_tmul]
  exact col

end Q484.Height.GeoN29
