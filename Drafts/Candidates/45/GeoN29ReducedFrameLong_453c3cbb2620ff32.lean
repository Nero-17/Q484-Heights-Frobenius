import GeoN41ReducedFrame
import GeoN29FiniteLong
import GeoN29MarkedScalarRows

namespace Q484.Height.GeoN29
open Filter

theorem reducedFrameLong : ∀ {R V D : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (I : Ideal R) (w₀ : Module.Basis (Fin 2) R V) (β : D) (T : D → Module.End R V)
    (H : ℕ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module (R ⧸ I^(n+1)) (H n)]
    (reduce : ∀ n, V → H n)
    (pull : ∀ n, D → Module.End (R ⧸ I^(n+1)) (H n))
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ I^(n+1)))
    (a : ∀ n, ((R ⧸ I^(n+1)) × (R ⧸ I^(n+1))) ≃ₗ[R ⧸ I^(n+1)] H n)
    (v : (R × R) ≃ₗ[R] V) (origin : w₀ = (Module.Basis.finTwoProd R).map v)
    (scalar : ∀ n x, reduce n (v x) =
      a n (algebraMap R (R ⧸ I^(n+1)) x.1, algebraMap R (R ⧸ I^(n+1)) x.2))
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
               (((a n).trans refineMap).symm (cover iw jw (a n (0,1)))).2])) → Test n Q)
    {S k L U O A G M : Type} [CommRing S] [Field k] [Field L] [Algebra k L] [Algebra R L]
    [AddCommGroup U] [Module k U] [DivisionRing A] [Ring D] [AddCommGroup G] [Module L G]
    [IsHausdorff I R] (δ : S →+* R) (X₀ : Matrix (Fin 2) (Fin 2) S)
    (vSrc : (k × k) ≃ₗ[k] U) (Tsrc : O → Module.End k U) (lift : O)
    (J : ℕ → Type) (F : ∀ m, J m → Matrix (Fin 2) (Fin 2) R)
    (doubleBall : (X₀.map δ).map (algebraMap R L) =
      (!![(vSrc.symm (Tsrc lift (vSrc (1,0)))).1, (vSrc.symm (Tsrc lift (vSrc (1,0)))).2;
          (vSrc.symm (Tsrc lift (vSrc (0,1)))).1, (vSrc.symm (Tsrc lift (vSrc (0,1)))).2] :
          Matrix (Fin 2) (Fin 2) k).map (algebraMap k L))
    (finite : ∀ᶠ m : ℕ in Filter.atTop, ∀ (j : J m) (n : ℕ),
      let π := Ideal.Quotient.mk (I ^ (n+1))
      (F m j).map π * X₀.map (π.comp δ) = Z n * (F m j).map π)
    (e : TensorProduct R L V ≃ₗ[L] G) (w : Module.Basis (Fin 2) L G)
    (frame : w = (w₀.baseChange L).map e)
    (inclD : D →+* A) (P : Aᵐᵒᵖ →+* Module.End L G)
    (ρ : A → Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ x, ρ x = (LinearMap.toMatrix w w (P (MulOpposite.op x))).transpose)
    (pullL : M → Module.End L G) (c₀ : M)
    (actual₀ : pullL c₀ = P (MulOpposite.op (inclD β)))
    (compatible : ∀ i : Fin 2, pullL c₀ (e (TensorProduct.tmul R (1 : L) (w₀ i))) =
      e (TensorProduct.tmul R (1 : L) (T β (w₀ i)))),
    (∀ n : ℕ, (LinearMap.toMatrix w₀ w₀ (T β)).transpose.map (Ideal.Quotient.mk (I^(n+1))) = Z n) ∧
    (X₀.map δ).map (algebraMap R L) =
      (!![(vSrc.symm (Tsrc lift (vSrc (1,0)))).1, (vSrc.symm (Tsrc lift (vSrc (1,0)))).2;
          (vSrc.symm (Tsrc lift (vSrc (0,1)))).1, (vSrc.symm (Tsrc lift (vSrc (0,1)))).2] :
          Matrix (Fin 2) (Fin 2) k).map (algebraMap k L) ∧
    ∀ᶠ m : ℕ in Filter.atTop, ∀ j : J m,
      (F m j).map (algebraMap R L) * (X₀.map δ).map (algebraMap R L) =
        ρ (inclD β) * (F m j).map (algebraMap R L) := by
  intro R V D _ _ _ I w₀ β T H _ _ reduce pull Z a v origin scalar Test hz test
  intro S k L U O A G M _ _ _ _ _ _ _ _ _ _ _ _ δ X₀ vSrc Tsrc lift J F doubleBall finite
  intro e w frame inclD P ρ rows pullL c₀ actual₀ compatible
  have reduction := reducedFrame I w₀ β T H reduce pull Z a v origin scalar Test hz test
  obtain ⟨ball, square⟩ := finiteLong I δ (algebraMap R L) X₀
    (LinearMap.toMatrix w₀ w₀ (T β)).transpose Z vSrc Tsrc lift J F doubleBall reduction finite
  have read := markedScalarRows w₀ β T e w frame inclD P ρ rows pullL c₀ actual₀ compatible
  rw [read] at square
  exact ⟨reduction, ball, square⟩

end Q484.Height.GeoN29
