import Mathlib

namespace Q484.Height.GeoN29

theorem doubleLong : ∀ {S R k L W V O : Type} [CommRing S] [CommRing R]
    [Field k] [Field L] [Algebra S k] [Algebra k L]
    [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
    (δ : S →+* R) (f : R →+* L)
    (hδ : f.comp δ = (algebraMap k L).comp (algebraMap S k))
    (X₀ : Matrix (Fin 2) (Fin 2) S)
    (w : (k × k) ≃ₗ[k] W) (G : Module.End k W)
    (v : (k × k) ≃ₗ[k] V) (T : O → Module.End k V) (lift : O)
    (e : W ≃ₗ[k] V) (_ : ∀ x, e (w x) = v x)
    (_ : ∀ x, e (G x) = T lift (e x))
    (_ : X₀.map (algebraMap S k) =
      !![(w.symm (G (w (1,0)))).1, (w.symm (G (w (1,0)))).2;
         (w.symm (G (w (0,1)))).1, (w.symm (G (w (0,1)))).2]),
    (X₀.map δ).map f =
      (!![(v.symm (T lift (v (1,0)))).1, (v.symm (T lift (v (1,0)))).2;
          (v.symm (T lift (v (0,1)))).1, (v.symm (T lift (v (0,1)))).2] :
          Matrix (Fin 2) (Fin 2) k).map (algebraMap k L) := by
  intro S R k L W V O _ _ _ _ _ _ _ _ _ _ δ f hδ X₀ w G v T lift e mark natural rows
  have coord (x : k × k) : w.symm (G (w x)) = v.symm (T lift (v x)) := by
    apply v.injective
    rw [← mark (w.symm (G (w x))), w.apply_symm_apply, natural, mark x, v.apply_symm_apply]
  have mapped : (X₀.map δ).map f = (X₀.map (algebraMap S k)).map (algebraMap k L) := by
    ext i j
    exact DFunLike.congr_fun hδ (X₀ i j)
  rw [mapped, rows, coord (1,0), coord (0,1)]

end Q484.Height.GeoN29
