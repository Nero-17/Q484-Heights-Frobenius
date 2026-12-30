import GeoN29TwoClasses
import GeoN29IntegralConjunction
import GeoN29IndexBoundary
import GeoN29MarkedCoverAction

namespace Q484.Height.GeoN29

theorem referenceConjunction : ∀ {R V D : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (I : Ideal R) (w₀ : Module.Basis (Fin 2) R V) (β : D) (T : D → Module.End R V)
    (H : ℕ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module (R ⧸ I^(n+1)) (H n)]
    (e : ∀ n, TensorProduct R (R ⧸ I^(n+1)) V ≃ₗ[R ⧸ I^(n+1)] H n)
    (pull : ∀ n, D → Module.End (R ⧸ I^(n+1)) (H n))
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)))
    (a : ∀ n, ((R ⧸ I^(n+1)) × (R ⧸ I^(n+1))) ≃ₗ[R ⧸ I^(n+1)] H n)
    (frame : ∀ n, (w₀.baseChange (R ⧸ I^(n+1))).map (e n) =
      (Module.Basis.finTwoProd (R ⧸ I^(n+1))).map (a n))
    (Test : ∀ n : ℕ, (Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) → Prop) → Prop)
    (hz : ∀ n Q, Test n Q → Q (Z n))
    (test : ∀ n : ℕ, ∀ Q : Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) → Prop,
      let S := R ⧸ I^(n+1)
      let w := (w₀.baseChange S).map (e n)
      (∀ {K X Y L M : Type} [AddCommGroup K] [Module S K]
        [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
        (B : Submodule S X) (B' : Submodule S Y)
        (cycles : L → M → X →ₗ[S] Y) (descend : ∀ i j, B ≤ B'.comap (cycles i j))
        (src : H n ≃ₗ[S] (X ⧸ B)) (dst : K ≃ₗ[S] (Y ⧸ B'))
        (refineMap : H n ≃ₗ[S] K) (cover : L → M → H n →ₗ[S] K)
        (i₀ : L) (j₀ : M) (iw : L) (jw : M),
        (∀ i j, cover i j = dst.symm.toLinearMap.comp
          ((B.mapQ B' (cycles i j) (descend i j)).comp src.toLinearMap)) →
        (∀ i j, cover i j = cover i₀ j₀) →
        (∀ i, refineMap (pull n β (w i)) = cover i₀ j₀ (w i)) →
        ∀ (x : Fin 2 → X) (y : Fin 2 → Y),
        (∀ i, src (w i) = Submodule.Quotient.mk (x i)) →
        (∀ i, dst (refineMap (e n (TensorProduct.tmul R 1 (T β (w₀ i))))) =
          Submodule.Quotient.mk (y i)) →
        (∀ i, cycles i₀ j₀ (x i) - y i ∈ B') →
        Q (!![(((a n).trans refineMap).symm (cover iw jw (a n (1,0)))).1,
               (((a n).trans refineMap).symm (cover iw jw (a n (1,0)))).2;
               (((a n).trans refineMap).symm (cover iw jw (a n (0,1)))).1,
               (((a n).trans refineMap).symm (cover iw jw (a n (0,1)))).2])) → Test n Q),
    ∀ n : ℕ, (LinearMap.toMatrix w₀ w₀ (T β)).transpose.map
      (Ideal.Quotient.mk (I^(n+1))) = Z n := by
  intro R V D _ _ _ I w₀ β T H _ _ e pull Z a frame Test hz test
  apply integralConjunction I w₀ β T H e pull Z
    (fun n => (w₀.baseChange (R ⧸ I^(n+1))).map (e n)) (fun _ => rfl)
  intro n
  refine twoClasses (a n) _ (frame n) β (pull n)
    (fun i => e n (TensorProduct.tmul R 1 (T β (w₀ i)))) (Z n) (Test n) (hz n) ?_
  intro Q accept
  refine test n Q ?_
  intro K X Y L M _ _ _ _ _ _ B B' cycles descend src dst refineMap cover i₀ j₀ iw jw hom ind marked x y hx hy hd
  have actual := markedCoverAction ((w₀.baseChange (R ⧸ I^(n+1))).map (e n))
    β (pull n) refineMap cover i₀ j₀ marked
  have delta := indexBoundary B B' cycles descend src dst cover hom i₀ j₀ ind x y hd iw jw
  exact accept B B' (cycles iw jw) (descend iw jw) src dst refineMap (cover iw jw)
    (by rw [ind iw jw]; exact actual) (hom iw jw) x y hx hy delta

end Q484.Height.GeoN29
