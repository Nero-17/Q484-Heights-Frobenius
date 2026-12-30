import GeoN29CoverBoundary
import GeoN29LevelCoverRows

namespace Q484.Height.GeoN29

theorem twoClasses : ∀ {R H D : Type} [CommRing R] [AddCommGroup H] [Module R H]
    (a : (R × R) ≃ₗ[R] H) (w : Module.Basis (Fin 2) R H)
    (frame : w = (Module.Basis.finTwoProd R).map a)
    (β : D) (pull : D → Module.End R H) (target : Fin 2 → H)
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
        (∀ i, dst (refineMap (target i)) = Submodule.Quotient.mk (y i)) →
        (∀ i, cycles (x i) - y i ∈ B') →
        Q (!![((a.trans refineMap).symm (coverMap (a (1,0)))).1,
               ((a.trans refineMap).symm (coverMap (a (1,0)))).2;
               ((a.trans refineMap).symm (coverMap (a (0,1)))).1,
               ((a.trans refineMap).symm (coverMap (a (0,1)))).2])) → Test Q),
    (∀ i, pull β (w i) = target i) ∧ Z = (LinearMap.toMatrix w w (pull β)).transpose := by
  intro R H D _ _ _ a w frame β pull target Z Test hz test
  apply hz (fun M => (∀ i, pull β (w i) = target i) ∧
    M = (LinearMap.toMatrix w w (pull β)).transpose)
  apply test
  intro K V W _ _ _ _ _ _ B B' cycles descend src dst refineMap coverMap actual homology x y hx hy hd
  refine ⟨?_, levelCoverRows a refineMap coverMap β pull actual w frame⟩
  intro i
  apply refineMap.injective
  exact coverBoundary B B' cycles descend src dst refineMap coverMap β pull actual homology
    (fun _ (j : Fin 2) => j) (fun j => w j) (fun j => refineMap (target j)) x y hx hy hd i

end Q484.Height.GeoN29
