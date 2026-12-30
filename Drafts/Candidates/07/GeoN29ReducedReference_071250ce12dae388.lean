import GeoN29ReferenceConjunction

namespace Q484.Height.GeoN29

theorem reducedReference : ∀ {R V D : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (I : Ideal R) (w₀ : Module.Basis (Fin 2) R V) (β : D) (T : D → Module.End R V)
    (H : ℕ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module (R ⧸ I^(n+1)) (H n)]
    (e : ∀ n, TensorProduct R (R ⧸ I^(n+1)) V ≃ₗ[R ⧸ I^(n+1)] H n)
    (reduce : ∀ n, V → H n)
    (pure : ∀ n z, e n (TensorProduct.tmul R 1 z) = reduce n z)
    (pull : ∀ n, D → Module.End (R ⧸ I^(n+1)) (H n))
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)))
    (a : ∀ n, ((R ⧸ I^(n+1)) × (R ⧸ I^(n+1))) ≃ₗ[R ⧸ I^(n+1)] H n)
    (frame : ∀ n, (w₀.baseChange (R ⧸ I^(n+1))).map (e n) =
      (Module.Basis.finTwoProd (R ⧸ I^(n+1))).map (a n))
    (Test : ∀ n : ℕ, (Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) → Prop) → Prop)
    (hz : ∀ n Q, Test n Q → Q (Z n))
    (test : ∀ n : ℕ, ∀ Q : Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)) → Prop,
      let S := R ⧸ I^(n+1)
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
        (∀ i, refineMap (pull n β (reduce n (w₀ i))) = cover i₀ j₀ (reduce n (w₀ i))) →
        ∀ (x : Fin 2 → X) (y : Fin 2 → Y),
        (∀ i, src (reduce n (w₀ i)) = Submodule.Quotient.mk (x i)) →
        (∀ i, dst (refineMap (reduce n (T β (w₀ i)))) =
          Submodule.Quotient.mk (y i)) →
        (∀ i, cycles i₀ j₀ (x i) - y i ∈ B') →
        Q (!![(((a n).trans refineMap).symm (cover iw jw (a n (1,0)))).1,
               (((a n).trans refineMap).symm (cover iw jw (a n (1,0)))).2;
               (((a n).trans refineMap).symm (cover iw jw (a n (0,1)))).1,
               (((a n).trans refineMap).symm (cover iw jw (a n (0,1)))).2])) → Test n Q),
    ∀ n : ℕ, (LinearMap.toMatrix w₀ w₀ (T β)).transpose.map
      (Ideal.Quotient.mk (I^(n+1))) = Z n := by
  intro R V D _ _ _ I w₀ β T H _ _ e reduce pure pull Z a frame Test hz test
  refine referenceConjunction I w₀ β T H e pull Z a frame Test hz ?_
  intro n Q S w accept
  refine test n Q ?_
  intro K X Y L M _ _ _ _ _ _ B B' cycles descend src dst refineMap cover i₀ j₀ iw jw hom ind marked x y hx hy hd
  have identify : ∀ i, ((w₀.baseChange (R ⧸ I^(n+1))).map (e n)) i = reduce n (w₀ i) := by
    intro i
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, pure]
  refine accept B B' cycles descend src dst refineMap cover i₀ j₀ iw jw hom ind ?_ x y ?_ ?_ hd
  · intro i
    rw [identify]
    exact marked i
  · intro i
    rw [identify]
    exact hx i
  · intro i
    rw [pure]
    exact hy i

end Q484.Height.GeoN29
