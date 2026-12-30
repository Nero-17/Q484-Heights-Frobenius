import Mathlib

namespace Q484.Height.GeoN29

theorem indexBoundary {R H K V W I J : Type} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (B : Submodule R V) (B' : Submodule R W)
    (cycles : I → J → V →ₗ[R] W)
    (descend : ∀ i j, B ≤ B'.comap (cycles i j))
    (src : H ≃ₗ[R] (V ⧸ B)) (dst : K ≃ₗ[R] (W ⧸ B'))
    (cover : I → J → H →ₗ[R] K)
    (homology : ∀ i j, cover i j = dst.symm.toLinearMap.comp
      ((B.mapQ B' (cycles i j) (descend i j)).comp src.toLinearMap))
    (i₀ : I) (j₀ : J) (independent : ∀ i j, cover i j = cover i₀ j₀)
    (x : Fin 2 → V) (y : Fin 2 → W)
    (reference : ∀ t, cycles i₀ j₀ (x t) - y t ∈ B') :
    ∀ i j t, cycles i j (x t) - y t ∈ B' := by
  intro i j t
  have h := LinearMap.congr_fun (independent i j) (src.symm (Submodule.Quotient.mk (x t)))
  rw [homology i j, homology i₀ j₀] at h
  change dst.symm (B.mapQ B' (cycles i j) (descend i j)
    (src (src.symm (Submodule.Quotient.mk (x t))))) =
    dst.symm (B.mapQ B' (cycles i₀ j₀) (descend i₀ j₀)
    (src (src.symm (Submodule.Quotient.mk (x t))))) at h
  rw [src.apply_symm_apply] at h
  have eq := dst.symm.injective h
  change (Submodule.Quotient.mk (cycles i j (x t)) : W ⧸ B') =
    Submodule.Quotient.mk (cycles i₀ j₀ (x t)) at eq
  rw [Submodule.Quotient.eq] at eq
  simpa only [sub_add_sub_cancel] using B'.add_mem eq (reference t)

end Q484.Height.GeoN29
